// Object.prototype methods keep the supplied receiver when used as functions.
export {};
const own = Object.prototype.hasOwnProperty;
const tag = Object.prototype.toString;
const obj = { v: 42 };
const xs = [1, 2];
const present: boolean = Reflect.apply(own, obj, ["v"]);
const arrayTag: string = Reflect.apply(tag, xs, []);
console.log(present, Reflect.apply(own, obj, ["missing"]), arrayTag);
console.log(own.call(obj, "v"), own.apply(obj, ["v"]), own.bind(obj)("v"), tag.call(xs));
console.log(Object.prototype.toString.call(null), tag.apply(undefined, []), Reflect.apply(tag, null, []));

Object.defineProperty(obj, "hidden", { value: 1, enumerable: false });
console.log(Reflect.apply(own, obj, ["hidden"]), Reflect.apply(Object.prototype.propertyIsEnumerable, obj, ["hidden"]));
const enumerable = Object.prototype.propertyIsEnumerable;
console.log(enumerable.call(obj, "hidden"), enumerable.apply(obj, ["v"]));
console.log(Reflect.apply(Object.prototype.isPrototypeOf, Object.prototype, [obj]), Reflect.apply(Object.prototype.valueOf, obj, []) === obj);
