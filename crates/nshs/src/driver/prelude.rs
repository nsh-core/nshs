//! The parts of the standard library that are written in TypeScript and
//! compiled with every program, or with those that use them.

/// A part of the prelude.
pub(crate) struct Prelude {
    /// `<prelude:...>`.
    pub(crate) name: &'static str,
    pub(crate) text: &'static str,
    /// Whether a program with this source uses it (`None`: every one does).
    used: Option<fn(&str) -> bool>,
}

impl Prelude {
    pub(crate) fn used_by<'a>(&self, mut texts: impl Iterator<Item = &'a str>) -> bool {
        self.used.is_none_or(|used| texts.any(used))
    }
}

macro_rules! preludes {
    ($($name:literal $(if $used:expr)?;)*) => {
        &[$(Prelude {
            name: concat!("<prelude:", $name, ">"),
            text: include_str!(concat!("../../prelude/", $name, ".ts")),
            used: preludes!(@used $($used)?),
        }),*]
    };
    (@used) => { None };
    (@used $used:expr) => { Some($used) };
}

/// Every part, in dependency order.
pub(crate) const PRELUDES: &[Prelude] = preludes! {
    "errors";
    "core";
    "math";
    "number";
    "string";
    "promise";
    "generator";
    "timers";
    "json";
    "array";
    "collections";
    "object";
    "object_prototype" if uses_object_prototype;
    "console";
    "modules" if |text| text.contains("import(");
    // Binary data uses `bigint` (`BigInt64Array`, `DataView.getBigInt64`), and
    // `Intl` writes them.
    "bigint" if |text| uses_bigint(text) || uses_binary(text) || uses_float16(text) || uses_intl(text);
    "symbol" if |text| uses_symbol(text) || uses_reflect(text);
    "date" if uses_intl;
    "intl" if uses_intl;
    "regexp" if uses_regexp;
    "arraybuffer" if |text| uses_binary(text) || uses_float16(text);
    "atomics" if uses_atomics;
    "html" if uses_html;
    "base64" if uses_base64;
    "float16" if uses_float16;
    "esnext" if |text| uses_esnext(text) || uses_disposable(text) || uses_reflect(text);
    "reflect" if uses_reflect;
    "disposable" if uses_disposable;
    "domexception" if |text| text.contains("DOMException");
    "globals" if |text| text.contains("globalThis");
};

/// All built-in prelude TypeScript sources (`(logical_name, source)`), for API
/// documentation generation (`nshs doc`).
pub fn prelude_sources() -> Vec<(&'static str, &'static str)> {
    let short = |name: &'static str| &name["<prelude:".len()..name.len() - 1];
    (PRELUDES.iter().map(|p| (short(p.name), p.text))).collect()
}

/// Whether `text` mentions `RegExp` or may contain a regular expression
/// literal (a `/` that starts an operand: after `(`, `,`, `=`, `:`, `[`,
/// `!`, `&`, `|`, `?`, `{`, `}`, `;`, a spread, an arrow, `return` or
/// another operator, or at the start).
fn uses_regexp(text: &str) -> bool {
    const OPERATORS: [&[u8]; 9] = [
        b"return", b"...", b"=>", b"typeof", b"yield", b"case", b"else", b" of", b" in",
    ];
    // String methods that may take a pattern or a replacement function.
    if ["RegExp", ".match(", ".matchAll(", ".search(", ".replace("]
        .iter()
        .any(|w| text.contains(w))
    {
        return true;
    }
    let b = text.as_bytes();
    for i in 0..b.len() {
        if b[i] != b'/' || matches!(b.get(i + 1), Some(b'/' | b'*')) {
            continue;
        }
        if i > 0 && matches!(b[i - 1], b'/' | b'*') {
            continue;
        }
        let mut j = i;
        while j > 0 && b[j - 1].is_ascii_whitespace() {
            j -= 1;
        }
        match j.checked_sub(1).map(|k| b[k]) {
            None => return true,
            Some(c) if b"(,=:[!&|?{};".contains(&c) => return true,
            _ if OPERATORS.iter().any(|w| b[..j].ends_with(w)) => return true,
            _ => {}
        }
    }
    false
}

/// Whether `text` mentions memory other threads could share.
fn uses_atomics(text: &str) -> bool {
    text.contains("SharedArrayBuffer") || text.contains("Atomics")
}

/// Whether `text` may call one of the methods that make HTML.
fn uses_html(text: &str) -> bool {
    const METHODS: [&str; 13] = [
        ".anchor(",
        ".big(",
        ".blink(",
        ".bold(",
        ".fixed(",
        ".fontcolor(",
        ".fontsize(",
        ".italics(",
        ".link(",
        ".small(",
        ".strike(",
        ".sub(",
        ".sup(",
    ];
    METHODS.iter().any(|m| text.contains(m))
}

/// Whether `text` mentions `Intl` or writes for people (`Date` does).
fn uses_intl(text: &str) -> bool {
    text.contains("Intl")
        || text.contains("Locale")
        || text.contains("locale")
        || text.contains("Date")
}

/// Whether `text` mentions `Reflect`, which is made of the others.
fn uses_reflect(text: &str) -> bool {
    text.contains("Reflect")
}

fn uses_symbol(text: &str) -> bool {
    text.contains("Symbol")
        || text.contains("symbol")
        || text.contains("PropertyKey")
        || text.contains("Disposable")
        || text.contains("using ")
}

/// Whether `text` mentions binary data: `ArrayBuffer`, `DataView` or a
/// typed array.
fn uses_binary(text: &str) -> bool {
    [
        "ArrayBuffer",
        "Atomics",
        "DataView",
        "Int8Array",
        "Uint8Array",
        "Uint8ClampedArray",
    ]
    .iter()
    .chain(&["Int16Array", "Uint16Array", "Int32Array", "Uint32Array"])
    .chain(&[
        "Float32Array",
        "Float64Array",
        "BigInt64Array",
        "BigUint64Array",
    ])
    .any(|w| text.contains(w))
}

/// Whether `text` mentions something of `prelude/esnext.ts`.
fn uses_esnext(text: &str) -> bool {
    const NAMES: [&str; 44] = [
        "with(",
        "toReversed",
        "toSorted",
        "toSpliced",
        "copyWithin",
        ".flat(",
        "fromAsync",
        "WellFormed",
        "substr(",
        "normalize(",
        "toExponential",
        "toPrecision",
        "groupBy",
        "getOrInsert",
        "getOwnProperty",
        "Object.create",
        "isFrozen",
        "isSealed",
        "isExtensible",
        "isPrototypeOf",
        "instanceof Object",
        "propertyIsEnumerable",
        "union(",
        "intersection(",
        "ifference(",
        "isSubsetOf",
        "isSupersetOf",
        "isDisjointFrom",
        "ReadonlySetLike",
        "FinalizationRegistry",
        "escape(",
        // (The methods of generators: those of arrays are the others'.)
        "values()",
        "keys()",
        "entries()",
        "matchAll(",
        "Generator",
        "function*",
        "function *",
        "Iterator",
        "take(",
        "drop(",
        "toArray(",
        "[Symbol.iterator]",
        "yield",
    ];
    NAMES.iter().any(|w| text.contains(w)) || text.contains("globalThis") && text.contains("escape")
}

/// Whether `text` mentions the base64 or hexadecimal text of a `Uint8Array`.
fn uses_base64(text: &str) -> bool {
    let methods = ["toBase64", "fromBase64", "FromBase64"];
    let hex = [".toHex(", "Array.fromHex(", ".setFromHex("];
    text.contains("Uint8Array") && methods.iter().chain(&hex).any(|w| text.contains(w))
}

fn uses_float16(text: &str) -> bool {
    text.contains("Float16") || text.contains("f16round")
}

fn uses_disposable(text: &str) -> bool {
    text.contains("DisposableStack") || text.contains("SuppressedError")
}

/// Whether `text` may read `Object.prototype` or its methods.
fn uses_object_prototype(text: &str) -> bool {
    [
        "prototype",
        "Prototype",
        "__proto__",
        "Reflect",
        "globalThis",
    ]
    .iter()
    .any(|w| text.contains(w))
}

/// Whether `text` mentions `bigint`, `BigInt` or a bigint literal (`12n`).
fn uses_bigint(text: &str) -> bool {
    if text.contains("bigint") || text.contains("BigInt") {
        return true;
    }
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$';
    for i in 1..b.len() {
        if b[i] == b'n' && b[i - 1].is_ascii_hexdigit() && !b.get(i + 1).copied().is_some_and(ident)
        {
            // The digits must start a token (not be the end of a name).
            let mut j = i - 1;
            while j > 0 && (b[j - 1].is_ascii_hexdigit() || b[j - 1] == b'x' || b[j - 1] == b'_') {
                j -= 1;
            }
            if b[j].is_ascii_digit() && (j == 0 || !ident(b[j - 1])) {
                return true;
            }
        }
    }
    false
}
