// `Object.prototype` and its callable methods, loaded when a program uses
// prototypes or `Reflect`.

function __isPrototypeOf(prototype: unknown, o: unknown): boolean {
  if (o === null || (typeof o !== "object" && typeof o !== "function")) {
    return false;
  }
  let of: unknown = __above(o);
  while (of !== null && of !== prototype) {
    of = __above(of);
  }
  return of !== null;
}

// These are functions for `Reflect.apply` and `bind`. Give them their own
// `call` and `apply` so those calls pass the receiver as an ordinary argument.
const __objectHasOwnProperty = function hasOwnProperty(this: unknown, key: string | number | symbol): boolean {
  return __hasOwnProperty(this, key);
};
__objectHasOwnProperty.call = __hasOwnProperty;
__objectHasOwnProperty.apply = (o: unknown, args: [string | number | symbol]): boolean => __hasOwnProperty(o, args[0]);

const __objectPropertyIsEnumerable = function propertyIsEnumerable(this: unknown, key: string | number | symbol): boolean {
  return __isEnumerable(this, key);
};
__objectPropertyIsEnumerable.call = __isEnumerable;
__objectPropertyIsEnumerable.apply = (o: unknown, args: [string | number | symbol]): boolean => __isEnumerable(o, args[0]);

const __objectIsPrototypeOf = function isPrototypeOf(this: unknown, o: unknown): boolean {
  return __isPrototypeOf(this, o);
};
__objectIsPrototypeOf.call = __isPrototypeOf;
__objectIsPrototypeOf.apply = (prototype: unknown, args: [unknown]): boolean => __isPrototypeOf(prototype, args[0]);

const __objectValueOf = function valueOf(this: Object): Object {
  return this;
};
__objectValueOf.call = (o: Object): Object => o;
__objectValueOf.apply = (o: Object, _args?: []): Object => o;

const __objectToString = function toString(this: unknown): string {
  return __objectTag(this);
};
__objectToString.call = __objectTag;
__objectToString.apply = (o: unknown, _args?: []): string => __objectTag(o);

namespace Object {
  /** The prototype of objects. */
  export const prototype = {
    hasOwnProperty: __objectHasOwnProperty,
    propertyIsEnumerable: __objectPropertyIsEnumerable,
    isPrototypeOf: __objectIsPrototypeOf,
    valueOf: __objectValueOf,
    toString: __objectToString,
  } as const;
}
