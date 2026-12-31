import base from "./vitest.config";

export default { ...base, test: { ...base.test, setupFiles: ["./__tests__/walk/dom.ts", "./__tests__/setup.ts"] } };
