// Direct calls on Object.prototype, String(Object.prototype), and public names.
export {};
console.log(String(Object.prototype), `${Object.prototype}`);
console.log(Object.prototype.toString());
console.log(Object.prototype.hasOwnProperty("toString"), Object.prototype.hasOwnProperty("missing"));

const p = Object.prototype;
console.log(p.toString(), p.hasOwnProperty("toString"), p.valueOf() === p, p.isPrototypeOf({}));

const o = { v: 1, own: Object.prototype.hasOwnProperty, tag: Object.prototype.toString };
console.log(o.own("v"), o.own("missing"), o.tag());

console.log(
  Object.prototype.hasOwnProperty.name,
  Object.prototype.propertyIsEnumerable.name,
  Object.prototype.isPrototypeOf.name,
  Object.prototype.valueOf.name,
  Object.prototype.toString.name,
);
