// Only indirect method calls: no other call site supplies receiver information.
export {};
const p = Object.prototype;
const obj = { v: 1 };
console.log(p.toString.call([1, 2]), p.hasOwnProperty.call(obj, "v"));
console.log(p.toString.apply(null, []), p.hasOwnProperty.apply(obj, ["missing"]));
console.log(p.toString.bind([1, 2])(), p.hasOwnProperty.bind(obj)("v"));
