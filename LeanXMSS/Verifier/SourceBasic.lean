import LeanXMSS.Verifier.Spec
import LeanXMSS.Verifier.Model
import Reasoning.SteleBody

/-!
# LeanXmssVerifier: Stele evaluation helpers

Evaluation facts for the expressions the specification uses, over a frame of `contract` whose
locals are given by lookups (`L.get? x = some v`), and the internal-call rule in the form the
specification's functions use it.
-/

open Stele ABI Ethereum
open LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS

@[simp, leanxmss_ev] theorem er_ok_bind {α β : Type} (a : α) (f : α → EvalResult β) :
    (bind (EvalResult.ok a) f : EvalResult β) = f a := rfl
@[simp, leanxmss_ev] theorem er_revert_bind {α β : Type} (f : α → EvalResult β) :
    (bind (EvalResult.revert : EvalResult α) f : EvalResult β) = .revert := rfl
@[simp, leanxmss_ev] theorem er_pure {α : Type} (a : α) : (pure a : EvalResult α) = .ok a := rfl

/-- The sizes `bytes18` and `bytes22`, as the specification's syntax tree has them. -/
abbrev n18 : Fin 32 := ⟨17, by decide⟩
abbrev n22 : Fin 32 := ⟨21, by decide⟩

/-- The body of the specification function `name`. -/
def fnBody (name : Ident) : List Stmt := ((lookupCallable? contract name).map (·.body)).getD []

/-- The frame of `contract` with locals `L`. -/
abbrev fr (L : Store) (imms : Store) : Frame := { contract := contract, locals := L, immutables := imms }

theorem ev_var {cfg : Config} {L imms : Store} {evm : EVM.State} {x : Ident} {v : Value}
    (h : L[x]? = some v) : evalExpr? cfg (fr L imms) evm (.var x) = .ok v := by
  simp [evalExpr?, h, EvalResult.ofOption]

theorem ev_int {cfg : Config} {L imms : Store} {evm : EVM.State} (n : Int) :
    evalExpr? cfg (fr L imms) evm (.intLit n) = .ok (.int n) := by
  simp [evalExpr?]

theorem lookupNth?_eq {α : Type} (l : List α) (i : Nat) : lookupNth? l i = l[i]? := by
  induction l generalizing i with
  | nil => simp [lookupNth?]
  | cons x xs ih => cases i <;> simp [lookupNth?, ih]

theorem updateNth?_eq {α : Type} (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    updateNth? l i v = some (l.set i v) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [updateNth?]
    | succ i => simp [updateNth?, ih i (by simpa using h)]

/-! ## Expression evaluation, one form at a time -/

section Eval
variable {cfg : Config} {st : Frame} {evm : EVM.State}

theorem ev_var' {x : Ident} {v : Value} (h : st.locals[x]? = some v) :
    evalExpr? cfg st evm (.var x) = .ok v := by
  simp [evalExpr?, h, EvalResult.ofOption]

@[leanxmss_ev] theorem ev_intLit (n : Int) : evalExpr? cfg st evm (.intLit n) = .ok (.int n) := by
  simp [evalExpr?]

@[leanxmss_ev] theorem ev_boolLit (b : Bool) : evalExpr? cfg st evm (.boolLit b) = .ok (.bool b) := by
  simp [evalExpr?]

@[leanxmss_ev] theorem ev_bytesLit (b : ByteArray) : evalExpr? cfg st evm (.bytesLit b) = .ok (.bytes b) := by
  simp [evalExpr?]

@[leanxmss_ev] theorem ev_fixedBytesLit (n : Fin 32) (l : List UInt8) :
    evalExpr? cfg st evm (.fixedBytesLit n l) = .ok (.fixedBytes n l) := by
  simp [evalExpr?]

/-! ### Constants -/

@[leanxmss_ev] theorem evx_const (name : Ident) :
    evalExpr? cfg st evm (.const name) = constantValue? st.contract name := by rw [evalExpr?]

@[leanxmss_ev] theorem const_CHAINS : constantValue? contract "CHAINS" = .ok (.int 72) := rfl
@[leanxmss_ev] theorem const_TARGET_SUM : constantValue? contract "TARGET_SUM" = .ok (.int 147) := rfl
@[leanxmss_ev] theorem const_HEIGHT : constantValue? contract "HEIGHT" = .ok (.int 32) := rfl
@[leanxmss_ev] theorem const_KEY_LENGTH : constantValue? contract "KEY_LENGTH" = .ok (.int 36) := rfl
@[leanxmss_ev] theorem const_MESSAGE_LENGTH :
    constantValue? contract "MESSAGE_LENGTH" = .ok (.int 36) := rfl
@[leanxmss_ev] theorem const_SIGNATURE_LENGTH :
    constantValue? contract "SIGNATURE_LENGTH" = .ok (.int 1894) := rfl
@[leanxmss_ev] theorem const_ADRS_CHAIN : constantValue? contract "ADRS_CHAIN" = .ok (.int 0) := rfl
@[leanxmss_ev] theorem const_ADRS_WOTS_PK :
    constantValue? contract "ADRS_WOTS_PK" = .ok (.int 1) := rfl
@[leanxmss_ev] theorem const_ADRS_TREE : constantValue? contract "ADRS_TREE" = .ok (.int 2) := rfl
@[leanxmss_ev] theorem const_FRAME : constantValue? contract "FRAME" = .ok (.fixedBytes ⟨27, by decide⟩
    [0, 26, 108, 101, 97, 110, 88, 77, 83, 83, 58, 110, 49, 56, 58, 104, 51, 50, 58, 119, 52, 118,
      55, 50, 84, 49, 52, 55]) := rfl

theorem ev_const {cfg : Config} {L imms : Store} {evm : EVM.State} {name : Ident} {v : Value}
    (h : constantValue? contract name = .ok v) :
    evalExpr? cfg (fr L imms) evm (.const name) = .ok v := by rw [evalExpr?]; exact h

@[leanxmss_ev] theorem pk_nil : evalPackedArgs? cfg st evm [] = .ok [] := by
  simp [evalPackedArgs?]

theorem pk_cons {ty : ABIType} {e : Expr} {rest : List (ABIType × Expr)} {v : Value}
    {h t : List UInt8} (hv : evalExpr? cfg st evm e = .ok v) (he : encodePackedValue? ty v = some h)
    (hr : evalPackedArgs? cfg st evm rest = .ok t) :
    evalPackedArgs? cfg st evm ((ty, e) :: rest) = .ok (h ++ t) := by
  rw [evalPackedArgs?]; simp [hv, he, hr, EvalResult.ofOption]

theorem ev_packed {args : List (ABIType × Expr)} {l : List UInt8}
    (h : evalPackedArgs? cfg st evm args = .ok l) :
    evalExpr? cfg st evm (.abiEncodePacked args) = .ok (.bytes (bs l)) := by
  rw [evalExpr?]; simp [h]

theorem ev_keccak {e : Expr} {b : ByteArray} (h : evalExpr? cfg st evm e = .ok (.bytes b)) :
    evalExpr? cfg st evm (.keccak256 e) = .ok (.fixedBytes ⟨31, by decide⟩ (KEC b).toList) := by
  rw [evalExpr?]; simp [h]

theorem ev_slice {be se ee : Expr} {b : ByteArray} {s e : Int}
    (hb : evalExpr? cfg st evm be = .ok (.bytes b)) (hs : evalExpr? cfg st evm se = .ok (.int s))
    (he : evalExpr? cfg st evm ee = .ok (.int e)) (h0 : 0 ≤ s) (hse : s ≤ e) (hle : e ≤ b.size) :
    evalExpr? cfg st evm (.bytesSlice be se ee) = .ok (.bytes (b.extract s.toNat e.toNat)) := by
  rw [evalExpr?]
  simp only [hb, hs, he, er_ok_bind, sliceBytes?]
  rw [if_neg (by simp; omega), if_neg (by simp; omega)]

theorem ev_cast {e : Expr} {ty : StorageType} {v w : Value} (h : evalExpr? cfg st evm e = .ok v)
    (hc : castValue? v ty = some w) : evalExpr? cfg st evm (.cast e ty) = .ok w := by
  rw [evalExpr?]; simp [h, hc, EvalResult.ofOption]

theorem ev_index {a i : Expr} {va vi : Value} (ha : evalExpr? cfg st evm a = .ok va)
    (hi : evalExpr? cfg st evm i = .ok vi) :
    evalExpr? cfg st evm (.index a i) = evalIndex? va vi := by
  rw [evalExpr?]; simp [ha, hi]

theorem ev_tupleGet {e : Expr} {vs : List Value} {i : Nat} {v : Value}
    (h : evalExpr? cfg st evm e = .ok (.tuple vs)) (hi : vs[i]? = some v) :
    evalExpr? cfg st evm (.tupleGet e i) = .ok v := by
  rw [evalExpr?]; simp [h, tupleGetValue?, hi]

theorem ev_ite {c a b : Expr} {cb : Bool} (hc : evalExpr? cfg st evm c = .ok (.bool cb)) :
    evalExpr? cfg st evm (.ite c a b) = if cb then evalExpr? cfg st evm a else evalExpr? cfg st evm b := by
  rw [evalExpr?]; cases cb <;> simp [hc]

theorem ev_and {a b : Expr} {x y : Bool} (ha : evalExpr? cfg st evm a = .ok (.bool x))
    (hb : evalExpr? cfg st evm b = .ok (.bool y)) :
    evalExpr? cfg st evm (.binary .and a b) = .ok (.bool (x && y)) := by
  rw [evalExpr?]; cases x <;> simp [ha, hb]

theorem ev_binary {op : BinaryOp} {a b : Expr} {va vb : Value} (hand : op ≠ .and) (hor : op ≠ .or)
    (ha : evalExpr? cfg st evm a = .ok va) (hb : evalExpr? cfg st evm b = .ok vb) :
    evalExpr? cfg st evm (.binary op a b) = evalBinaryOp? op va vb := by
  rw [evalExpr?.eq_def]
  cases op <;> first | exact absurd rfl hand | exact absurd rfl hor | simp [ha, hb]

theorem ev_len_local {x : Ident} {b : ByteArray} (h : st.locals[x]? = some (.bytes b)) :
    evalExpr? cfg st evm (.arrayLength .localVar { base := x, steps := [] }) = .ok (.int b.size) := by
  rw [evalExpr?]; simp [h, readLocalPath?]

/-! ### The same, as unconditional one-step equations for `simp only` -/

@[leanxmss_ev] theorem evx_var (x : Ident) :
    evalExpr? cfg st evm (.var x) = EvalResult.ofOption .unboundVariable (st.locals[x]?) := by
  simp [evalExpr?]

@[simp, leanxmss_ev] theorem ofOption_some {α : Type} (e : EvalError) (a : α) :
    EvalResult.ofOption e (some a) = .ok a := rfl
@[simp, leanxmss_ev] theorem ofOption_none {α : Type} (e : EvalError) :
    EvalResult.ofOption e (none : Option α) = .error e := rfl

@[leanxmss_ev] theorem evx_packed (args : List (ABIType × Expr)) :
    evalExpr? cfg st evm (.abiEncodePacked args) =
      bind (evalPackedArgs? cfg st evm args) (fun l => .ok (.bytes (bs l))) := by
  rw [evalExpr?]; rfl

@[leanxmss_ev] theorem pkx_cons (ty : ABIType) (e : Expr) (rest : List (ABIType × Expr)) :
    evalPackedArgs? cfg st evm ((ty, e) :: rest) =
      bind (evalExpr? cfg st evm e) (fun v =>
        bind (EvalResult.ofOption .typeError (encodePackedValue? ty v)) (fun h =>
          bind (evalPackedArgs? cfg st evm rest) (fun t => .ok (h ++ t)))) := by
  rw [evalPackedArgs?]; rfl

@[leanxmss_ev] theorem evx_keccak (e : Expr) :
    evalExpr? cfg st evm (.keccak256 e) =
      bind (evalExpr? cfg st evm e) (fun v => match v with
        | .bytes ba => .ok (.fixedBytes ⟨31, by decide⟩ (KEC ba).toList)
        | _ => .error .typeError) := by
  rw [evalExpr?]; rfl

@[leanxmss_ev] theorem evx_slice (a b c : Expr) :
    evalExpr? cfg st evm (.bytesSlice a b c) =
      bind (evalExpr? cfg st evm a) (fun va => bind (evalExpr? cfg st evm b) (fun vb =>
        bind (evalExpr? cfg st evm c) (fun vc => match va, vb, vc with
          | .bytes ba, .int s, .int e => sliceBytes? ba s e
          | _, _, _ => .error .typeError))) := by
  rw [evalExpr?]; rfl

@[leanxmss_ev] theorem evx_cast (e : Expr) (ty : StorageType) :
    evalExpr? cfg st evm (.cast e ty) =
      bind (evalExpr? cfg st evm e) (fun v => EvalResult.ofOption .typeError (castValue? v ty)) := by
  rw [evalExpr?]

@[leanxmss_ev] theorem evx_index (a i : Expr) :
    evalExpr? cfg st evm (.index a i) =
      bind (evalExpr? cfg st evm a) (fun va => bind (evalExpr? cfg st evm i) (fun vi => evalIndex? va vi)) := by
  rw [evalExpr?]

@[leanxmss_ev] theorem evx_tupleGet (e : Expr) (i : Nat) :
    evalExpr? cfg st evm (.tupleGet e i) = bind (evalExpr? cfg st evm e) (fun v => tupleGetValue? v i) := by
  rw [evalExpr?]

@[leanxmss_ev] theorem evx_add (a b : Expr) :
    evalExpr? cfg st evm (.binary .add a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .add x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_sub (a b : Expr) :
    evalExpr? cfg st evm (.binary .sub a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .sub x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_mul (a b : Expr) :
    evalExpr? cfg st evm (.binary .mul a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .mul x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_div (a b : Expr) :
    evalExpr? cfg st evm (.binary .div a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .div x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_mod (a b : Expr) :
    evalExpr? cfg st evm (.binary .mod a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .mod x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_exp (a b : Expr) :
    evalExpr? cfg st evm (.binary .exp a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .exp x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_eq (a b : Expr) :
    evalExpr? cfg st evm (.binary .eq a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .eq x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_ne (a b : Expr) :
    evalExpr? cfg st evm (.binary .ne a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .ne x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_lt (a b : Expr) :
    evalExpr? cfg st evm (.binary .lt a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .lt x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_shr (t : ABI.IntType) (a b : Expr) :
    evalExpr? cfg st evm (.binary (.shr t) a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? (.shr t) x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_shl (t : ABI.IntType) (a b : Expr) :
    evalExpr? cfg st evm (.binary (.shl t) a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? (.shl t) x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evx_bitAnd (t : ABI.IntType) (a b : Expr) :
    evalExpr? cfg st evm (.binary (.bitAnd t) a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? (.bitAnd t) x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

@[leanxmss_ev] theorem evsx_cons (e : Expr) (es : List Expr) :
    evalExprs? cfg st evm (e :: es) =
      bind (evalExpr? cfg st evm e) (fun v => bind (evalExprs? cfg st evm es) (fun vs => .ok (v :: vs))) := by
  rw [evalExprs?]; rfl

/-! ### Operations on integers -/

@[leanxmss_ev] theorem bo_add (x y : Int) : evalBinaryOp? .add (.int x) (.int y) = .ok (.int (x + y)) := rfl
@[leanxmss_ev] theorem bo_sub (x y : Int) : evalBinaryOp? .sub (.int x) (.int y) = .ok (.int (x - y)) := rfl
@[leanxmss_ev] theorem bo_mul (x y : Int) : evalBinaryOp? .mul (.int x) (.int y) = .ok (.int (x * y)) := rfl
@[leanxmss_ev] theorem bo_lt (x y : Int) :
    evalBinaryOp? .lt (.int x) (.int y) = .ok (.bool (decide (x < y))) := rfl
@[leanxmss_ev] theorem bo_div (x y : Int) (h : y ≠ 0) :
    evalBinaryOp? .div (.int x) (.int y) = .ok (.int (x / y)) := by simp [evalBinaryOp?, h]
@[leanxmss_ev] theorem bo_mod (x y : Int) (h : y ≠ 0) :
    evalBinaryOp? .mod (.int x) (.int y) = .ok (.int (x % y)) := by simp [evalBinaryOp?, h]
@[leanxmss_ev] theorem bo_exp (x : Int) (n : Nat) :
    evalBinaryOp? .exp (.int x) (.int (n : Int)) = .ok (.int (x ^ n)) := by
  simp [evalBinaryOp?]
@[leanxmss_ev] theorem bo_eq (x y : Value) (hx : ∀ a b, x ≠ .storageRef a b)
    (hy : ∀ a b, y ≠ .storageRef a b) : evalBinaryOp? .eq x y = .ok (.bool (x == y)) := by
  cases x <;> cases y <;> first | rfl | (exfalso; exact hx _ _ rfl) | (exfalso; exact hy _ _ rfl)
@[leanxmss_ev] theorem bo_ne (x y : Value) (hx : ∀ a b, x ≠ .storageRef a b)
    (hy : ∀ a b, y ≠ .storageRef a b) : evalBinaryOp? .ne x y = .ok (.bool (!(x == y))) := by
  cases x <;> cases y <;> first | rfl | (exfalso; exact hx _ _ rfl) | (exfalso; exact hy _ _ rfl)

@[leanxmss_ev] theorem bo_shr_u (n : Nat) (h) (x s : Nat) (hx : x < 2 ^ n) (hs : s < n) :
    evalBinaryOp? (.shr (.uint ⟨n, h⟩)) (.int (x : Int)) (.int (s : Int)) =
      .ok (.int ((x / 2 ^ s : Nat) : Int)) := by
  have hx' : ((x : Int) % ((2 ^ n : Nat) : Int)) = x := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
  simp only [evalBinaryOp?, normalizeInt, EVM.twoPow, IntType.bitWidth]
  simp only [Int.natCast_nonneg, not_lt.mpr, if_false, Int.toNat_natCast]
  rw [if_neg (by omega)]
  have hx'' : (x : Int) % 2 ^ n = x := by exact_mod_cast hx'
  simp [hx'']

theorem bo_shl_u256 (h) (x s : Nat) (hs : s < 256) (hx : x * 2 ^ s < 2 ^ 256) :
    evalBinaryOp? (.shl (.uint ⟨256, h⟩)) (.int (x : Int)) (.int (s : Int)) =
      .ok (.int ((x * 2 ^ s : Nat) : Int)) := by
  have hx' : (((x * 2 ^ s : Nat) : Int) % ((2 ^ 256 : Nat) : Int)) = (x * 2 ^ s : Nat) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
  simp only [evalBinaryOp?, normalizeInt, EVM.twoPow, IntType.bitWidth]
  rw [if_neg (by omega), if_neg (by simp; omega)]
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  exact congrArg (fun z => EvalResult.ok (Value.int z)) (by push_cast at hx' ⊢; exact hx')

@[leanxmss_ev] theorem bo_and_u (n : Nat) (h) (x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    evalBinaryOp? (.bitAnd (.uint ⟨n, h⟩)) (.int (x : Int)) (.int (y : Int)) =
      .ok (.int ((x &&& y : Nat) : Int)) := by
  have hxy : x &&& y < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hx
  simp only [evalBinaryOp?, evalIntBitwise, normalizeInt, EVM.twoPow, IntType.bitWidth]
  have e1 : ((x : Int) % ((2 ^ n : Nat) : Int)) = x := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
  have e2 : ((y : Int) % ((2 ^ n : Nat) : Int)) = y := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hy)
  have e3 : (((x &&& y : Nat) : Int) % ((2 ^ n : Nat) : Int)) = (x &&& y : Nat) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hxy)
  simp only [Int.ofNat_eq_natCast] at *
  rw [e1, e2]; simp only [Int.toNat_natCast]
  exact congrArg (fun z => EvalResult.ok (Value.int z)) e3

@[leanxmss_ev] theorem bo_eq_int (x y : Int) :
    evalBinaryOp? .eq (.int x) (.int y) = .ok (.bool (decide (x = y))) := by
  rw [bo_eq _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

@[leanxmss_ev] theorem bo_eq_bytes (x y : ByteArray) :
    evalBinaryOp? .eq (.bytes x) (.bytes y) = .ok (.bool (decide (x = y))) := by
  rw [bo_eq _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

theorem bo_eq_fixed (n : Fin 32) (x y : List UInt8) :
    evalBinaryOp? .eq (.fixedBytes n x) (.fixedBytes n y) = .ok (.bool (decide (x = y))) := by
  rw [bo_eq _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

@[leanxmss_ev] theorem bo_ne_int (x y : Int) :
    evalBinaryOp? .ne (.int x) (.int y) = .ok (.bool (!decide (x = y))) := by
  rw [bo_ne _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-! ### Packing, slicing, arrays -/

@[leanxmss_ev] theorem enc_bytes (b : ByteArray) : encodePackedValue? .bytes (.bytes b) = some b.toList := rfl

@[leanxmss_ev] theorem enc_fixed (n : Fin 32) (l : List UInt8) (h : l.length = n.val + 1) :
    encodePackedValue? (.elem (.bytes n)) (.fixedBytes n l) = some l := by
  simp [encodePackedValue?, fixedBytesSize, h]

/-- A fixed-size value in `bytes.concat`. -/
@[leanxmss_ev] theorem enc_cat (n : Fin 32) (l : List UInt8) (h : l.length = n.val + 1) :
    encodePackedValue? .bytes (.fixedBytes n l) = some l := by
  simp [encodePackedValue?, fixedBytesSize, h]

@[leanxmss_ev] theorem enc_kec (b : ByteArray) (h h' : 31 < 32) :
    encodePackedValue? (.elem (.bytes ⟨31, h⟩)) (.fixedBytes ⟨31, h'⟩ (KEC b).toList) =
      some (KEC b).toList :=
  enc_fixed _ _ (KEC_toList_length b)

/-- `bytesN(b)` of a dynamic `b` of exactly `N` bytes. -/
theorem cast_bytes_fixed (n : Fin 32) (l : Bytes) (h : l.length = n.val + 1) :
    castValue? (.bytes (bs l)) (.elem (.bytes n)) = some (.fixedBytes n l) := by
  rw [castValue_bytes_fixedBytes, bs_toList, resizeBytesRight_of_le (by simp [fixedBytesSize, h])]
  simp [fixedBytesSize, ← h]

/-- `bytes18(h)` of a hash `h`: its first 18 bytes. -/
theorem cast_kec_18 (b : ByteArray) (h : 31 < 32) :
    castValue? (.fixedBytes ⟨31, h⟩ (KEC b).toList) (.elem (.bytes n18)) =
      some (.fixedBytes n18 ((KEC b).toList.take 18)) := by
  rw [castValue_fixedBytes_resize (by simp [Fin.ext_iff]) (by simp [fixedBytesSize]),
    resizeBytesRight_of_le (by simp [fixedBytesSize])]
  rfl

/-- `bytesN(v)` of an integer `v`: its `N` low bytes, big-endian. -/
theorem cast_int_fixed (n : Fin 32) (v : Nat) (hv : v < 2 ^ 256) :
    castValue? (.int (v : Int)) (.elem (.bytes n)) = some (.fixedBytes n (be (n.val + 1) v)) := by
  simp only [castValue?, if_neg (show ¬ (v : Int) < 0 by omega), Int.toNat_natCast, EVM.Word.ofNat]
  rw [toBytesBE_drop_eq_be _ _ (by omega) hv]

/-- Byte `i` of a fixed-size value. -/
theorem index_fixed (n : Fin 32) (l : Bytes) (i : Nat) (hl : l.length = n.val + 1) (h : i < l.length) :
    evalIndex? (.fixedBytes n l) (.int (i : Int)) = .ok (.fixedBytes ⟨0, by decide⟩ [l.getD i 0]) := by
  have hv : fixedBytesValid n l = true := by simp [fixedBytesValid, fixedBytesSize, hl]
  simp [evalIndex?, evalFixedBytesIndex?, hv, evalByteIndex?, h, lookupNth?_eq]

@[leanxmss_ev] theorem slice_ok (b : ByteArray) (s e : Int) (h0 : 0 ≤ s) (hse : s ≤ e)
    (hle : e ≤ (b.size : Int)) : sliceBytes? b s e = .ok (.bytes (b.extract s.toNat e.toNat)) := by
  simp only [sliceBytes?]
  rw [if_neg (by simp; omega), if_neg (by simp; omega)]

@[leanxmss_ev] theorem cast_int_uint (z : Int) (b : ABI.BitWidth) :
    castValue? (.int z) (.elem (.int (.uint b))) = some (.int (z % (2 ^ b.val : Nat))) := by
  simp [castValue?, normalizeInt, EVM.twoPow]

/-- `uint256(v)` of an integer already in range. -/
theorem cast_nat_uint (n : Nat) (h) (v : Nat) (hv : v < 2 ^ n) :
    castValue? (.int (v : Int)) (.elem (.int (.uint ⟨n, h⟩))) = some (.int (v : Int)) := by
  rw [cast_int_uint]
  exact congrArg (fun z => some (Value.int z)) (Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv))

@[leanxmss_ev] theorem evx_ite (c a b : Expr) :
    evalExpr? cfg st evm (.ite c a b) = bind (evalExpr? cfg st evm c) (fun v => match v with
      | .bool true => evalExpr? cfg st evm a
      | .bool false => evalExpr? cfg st evm b
      | _ => .error .typeError) := by
  rw [evalExpr?]; rfl

theorem evx_newArray (ty : StorageType) (e : Expr) :
    evalExpr? cfg st evm (.newArray ty e) = bind (evalExpr? cfg st evm e) (fun v => match v with
      | .int n => if n < 0 then .error .typeError else
          bind (defaultValue? ty) (fun d => .ok (.array (List.replicate n.toNat d)))
      | _ => .error .typeError) := by
  rw [evalExpr?]; rfl

theorem evs_congr {es : List Expr} {vs vs' : List Value} (h : evalExprs? cfg st evm es = .ok vs)
    (hv : vs = vs') : evalExprs? cfg st evm es = .ok vs' := hv ▸ h

theorem ev_congr {e : Expr} {v v' : Value} (h : evalExpr? cfg st evm e = .ok v)
    (hv : v = v') : evalExpr? cfg st evm e = .ok v' := hv ▸ h

end Eval

/-! ## Function bodies and internal calls -/

theorem fbody_return {cfg : Config} {L imms : Store} {evm : EVM.State} {es : List Expr}
    {vs : List Value} (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    ExecFuncBody fork cfg (fr L imms) evm [.return es] (.returned (fr L imms) evm (some vs)) :=
  .execBlockRet (.consReturn (.return h))

/-- An internal call to a specification function whose body returns `vs`. -/
theorem call_ret {cfg : Config} {L imms : Store} {evm : EVM.State} {name retVar : Ident}
    {args : List Expr} {argVals : List Value} {callee : CallableDecl} {locals : Store} {s : Frame}
    {vs : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some vs))) :
    ExecStmt fork cfg (fr L imms) evm (.internalCall name args retVar)
      (.ok (fr (L.insert retVar (collapseReturns vs)) imms) evm) :=
  ExecStmt.internalCallReturn hargs hl hb hbody

theorem evs_cons {cfg : Config} {stele : Frame} {evm : EVM.State} {e : Expr} {es : List Expr}
    {v : Value} {vs : List Value} (h : evalExpr? cfg stele evm e = .ok v)
    (hs : evalExprs? cfg stele evm es = .ok vs) :
    evalExprs? cfg stele evm (e :: es) = .ok (v :: vs) := by
  simp [evalExprs?, h, hs]

@[leanxmss_ev] theorem evs_nil {cfg : Config} {stele : Frame} {evm : EVM.State} :
    evalExprs? cfg stele evm [] = .ok [] := rfl

/-- Look up a local in a store built by `insert`s. -/
macro "lk" : tactic => `(tactic| simp (config := { decide := true }) only
  [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty, ite_true, ite_false])

/-- Look up a local, closing the goal from a hypothesis about the store below the `insert`s. -/
macro "lkx" : tactic => `(tactic| ((try lk) <;> first | rfl | assumption))

/-- Evaluate expressions over a store built by `insert`s, slicing within known lengths. -/
syntax "evd" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| evd [$ts,*]) => `(tactic| simp (config := { decide := true })
      (disch := first | omega | (simp; omega) | simp) only [leanxmss_ev,
        Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty, ite_true, ite_false,
        collapseReturns, $ts,*])
  | `(tactic| evd) => `(tactic| evd [])

example (u v w : Value) :
    ((((∅ : Store).insert "payload" u).insert "a" v).insert "parameter" w)["a"]? = some v := by
  lk

/-! ## Blocks, statement by statement -/

section Blocks
variable {cfg : Config} {L imms : Store} {evm : EVM.State} {r : ExecResult} {rest : List Stmt}

theorem bl_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x v) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.letDecl x ty e :: rest) r :=
  .consNormal (ExecStmt.letDecl h) k

theorem bl_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x v) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.assign .localVar { base := x, steps := [] } e :: rest) r :=
  .consNormal (ExecStmt.assign (Or.inl rfl) h
    (by simp [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?])) k

theorem bl_require {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (k : ExecBlock fork cfg (fr L imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.require c :: rest) r :=
  .consNormal (ExecStmt.requireTrue h) k

theorem bl_require_false {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false)) :
    ExecBlock fork cfg (fr L imms) evm (.require c :: rest) .reverted :=
  .consRevert (ExecStmt.requireFalse h)

theorem bl_return {es : List Expr} {vs : List Value}
    (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    ExecBlock fork cfg (fr L imms) evm (.return es :: rest) (.returned (fr L imms) evm (some vs)) :=
  .consReturn (ExecStmt.return h)

theorem bl_ite_false {c : Expr} {thenB : List Stmt}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false))
    (k : ExecBlock fork cfg (fr L imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.ite c thenB [] :: rest) r :=
  .consNormal (ExecStmt.iteFalse h .nil) k

theorem bl_nil : ExecBlock fork cfg (fr L imms) evm [] (.ok (fr L imms) evm) := .nil

/-- An internal call whose callee returns `vs`, followed by the rest of the block. -/
theorem bl_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {s : Frame} {vs : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some vs)))
    (k : ExecBlock fork cfg (fr (L.insert retVar (collapseReturns vs)) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.internalCall name args retVar :: rest) r :=
  .consNormal (call_ret hargs hl hb hbody) k

/-- A `for` loop that runs `N` times, with the invariant `Q k` after `k` iterations. -/
theorem bl_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ ∃ L2,
      ExecBlock fork cfg (fr L1 imms) evm post (.ok (fr L2 imms) evm) ∧ Q (k + 1) L2)
    (k : ∀ L', Q N L' → ExecBlock fork cfg (fr L' imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.for init cond post body :: rest) r := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms) (evm := evm)
    (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  exact .consNormal (ExecStmt.for hinit hl) (k L' (by simpa using hq))

/-! ### Blocks that return `vs`, from some final frame -/

/-- The block `stmts` returns `vs` from the frame with locals `L`. -/
def BRet (fork : Ethereum.Fork) (cfg : Config) (L imms : Store) (evm : EVM.State) (stmts : List Stmt)
    (vs : List Value) : Prop :=
  ∃ s, ExecBlock fork cfg (fr L imms) evm stmts (.returned s evm (some vs))

variable {vs : List Value}

theorem br_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BRet fork cfg (L.insert x v) imms evm rest vs) :
    BRet fork cfg L imms evm (.letDecl x ty e :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_let h hk⟩

theorem br_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BRet fork cfg (L.insert x v) imms evm rest vs) :
    BRet fork cfg L imms evm (.assign .localVar { base := x, steps := [] } e :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_assign hx h hk⟩

theorem br_require {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (k : BRet fork cfg L imms evm rest vs) : BRet fork cfg L imms evm (.require c :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_require h hk⟩

theorem br_return {es : List Expr} (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    BRet fork cfg L imms evm (.return es :: rest) vs := ⟨_, bl_return h⟩

theorem br_ite_false {c : Expr} {thenB : List Stmt}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false)) (k : BRet fork cfg L imms evm rest vs) :
    BRet fork cfg L imms evm (.ite c thenB [] :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_ite_false h hk⟩

theorem br_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {rv : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ∃ s, ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some rv)))
    (k : BRet fork cfg (L.insert retVar (collapseReturns rv)) imms evm rest vs) :
    BRet fork cfg L imms evm (.internalCall name args retVar :: rest) vs :=
  let ⟨_, hk⟩ := k; let ⟨_, hbd⟩ := hbody; ⟨_, bl_call hargs hl hb hbd hk⟩

theorem br_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ ∃ L2,
      ExecBlock fork cfg (fr L1 imms) evm post (.ok (fr L2 imms) evm) ∧ Q (k + 1) L2)
    (k : ∀ L', Q N L' → BRet fork cfg L' imms evm rest vs) :
    BRet fork cfg L imms evm (.for init cond post body :: rest) vs := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  obtain ⟨s, hk⟩ := k L' (by simpa using hq)
  exact ⟨s, .consNormal (ExecStmt.for hinit hl) hk⟩

theorem fb_of_br {body : List Stmt} (h : BRet fork cfg L imms evm body vs) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm body (.returned s evm (some vs)) :=
  let ⟨_, hb⟩ := h; ⟨_, .execBlockRet hb⟩

theorem bl_assign_idx {x iv : Ident} {e : Expr} {v : Value} {elems : List Value} {i : Nat}
    (hx : L[x]? = some (.array elems)) (hi : L[iv]? = some (.int (i : Int))) (hlt : i < elems.length)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x (.array (elems.set i v))) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm
      (.assign .localVar { base := x, steps := [.aindex (.var iv)] } e :: rest) r := by
  refine .consNormal (ExecStmt.assign (Or.inl rfl) h ?_) k
  simp [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?, evalExpr?, hi,
    hlt, lookupIndex?, updateIndex?, intToNat?, lookupNth?_eq]
  rw [if_neg (by omega)]
  simp [updateNth?_eq _ _ _ hlt, List.getElem?_eq_getElem hlt]

/-! ### Blocks that finish normally, with a postcondition on the final locals -/

/-- The block `stmts` finishes normally from locals `L`, in locals satisfying `Post`. -/
def BOk (fork : Ethereum.Fork) (cfg : Config) (L imms : Store) (evm : EVM.State) (stmts : List Stmt)
    (Post : Store → Prop) : Prop :=
  ∃ L', ExecBlock fork cfg (fr L imms) evm stmts (.ok (fr L' imms) evm) ∧ Post L'

variable {Post : Store → Prop}

theorem bo_nil (h : Post L) : BOk fork cfg L imms evm [] Post := ⟨L, .nil, h⟩

theorem bo_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BOk fork cfg (L.insert x v) imms evm rest Post) :
    BOk fork cfg L imms evm (.letDecl x ty e :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; ⟨_, bl_let h hk, hp⟩

theorem bo_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BOk fork cfg (L.insert x v) imms evm rest Post) :
    BOk fork cfg L imms evm (.assign .localVar { base := x, steps := [] } e :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; ⟨_, bl_assign hx h hk, hp⟩

theorem bo_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {rv : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ∃ s, ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some rv)))
    (k : BOk fork cfg (L.insert retVar (collapseReturns rv)) imms evm rest Post) :
    BOk fork cfg L imms evm (.internalCall name args retVar :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; let ⟨_, hbd⟩ := hbody; ⟨_, bl_call hargs hl hb hbd hk, hp⟩

theorem bo_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L →
      BOk fork cfg L imms evm body (fun L1 => BOk fork cfg L1 imms evm post (Q (k + 1))))
    (k : ∀ L', Q N L' → BOk fork cfg L' imms evm rest Post) :
    BOk fork cfg L imms evm (.for init cond post body :: rest) Post := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  obtain ⟨L'', hk, hp⟩ := k L' (by simpa using hq)
  exact ⟨L'', .consNormal (ExecStmt.for hinit hl) hk, hp⟩

end Blocks

/-! ## `th` -/

theorem th_eval {cfg : Config} {L imms : Store} {evm : EVM.State} {P a x : Bytes}
    (hPl : P.length = 18) (hal : a.length = 22)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (ha : L["a"]? = some (.fixedBytes n22 a))
    (hx : L["payload"]? = some (.bytes (bs x))) :
    evalExprs? cfg (fr L imms) evm
      [.cast (.keccak256 (.abiEncodePacked
        [(.bytes, .var "parameter"), (.bytes, .var "a"),
          (.bytes, .var "payload")])) (.elem (.bytes n18))] = .ok [.fixedBytes n18 (th P a x)] := by
  refine evs_cons (ev_cast (ev_keccak (ev_packed (pk_cons (ev_var' hP) (enc_cat _ _ hPl)
    (pk_cons (ev_var' ha) (enc_cat _ _ hal) (pk_cons (ev_var' hx) (enc_bytes _) pk_nil))))) ?_)
    evs_nil
  rw [cast_kec_18]
  simp [th, kec, List.append_assoc]

theorem lookup_th : lookupCallable? contract "th" = some
    { params := [⟨"parameter", .elem (.bytes n18)⟩, ⟨"a", .elem (.bytes n22)⟩, ⟨"payload", .bytes⟩],
      returnType := [.elem (.bytes n18)], body := fnBody "th" } := rfl

theorem th_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P a x : Bytes}
    (hPl : P.length = 18) (hal : a.length = 22)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (ha : L["a"]? = some (.fixedBytes n22 a))
    (hx : L["payload"]? = some (.bytes (bs x))) :
    ExecFuncBody fork cfg (fr L imms) evm (fnBody "th")
      (.returned (fr L imms) evm (some [.fixedBytes n18 (th P a x)])) :=
  fbody_return (th_eval hPl hal hP ha hx)

/-- `var next = th(P, a, x)`. -/
theorem call_th {cfg : Config} {L imms : Store} {evm : EVM.State} {args : List Expr} {retVar : Ident}
    {P a x : Bytes} (hPl : P.length = 18) (hal : a.length = 22)
    (hargs : evalExprs? cfg (fr L imms) evm args =
      .ok [.fixedBytes n18 P, .fixedBytes n22 a, .bytes (bs x)]) :
    ExecStmt fork cfg (fr L imms) evm (.internalCall "th" args retVar)
      (.ok (fr (L.insert retVar (.fixedBytes n18 (th P a x))) imms) evm) :=
  call_ret hargs lookup_th rfl (th_body hPl hal (by lk) (by lk) (by lk))

end LeanXMSS
