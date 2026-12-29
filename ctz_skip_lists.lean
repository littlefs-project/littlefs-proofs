
module

import Mathlib

open Classical
open scoped Finset
open Polynomial

open scoped Topology

noncomputable section

--set_option pp.all true
--set_option pp.notation false -- good for unknown syntax
--set_option pp.numeralTypes true
set_option pp.funBinderTypes true
set_option pp.coercions.types true
--set_option pp.explicit true

-- broken in decreasing_by proofs?
set_option linter.unusedVariables false


-- these can be defined over any Nat

--def ctz (x : Nat) : Nat
--  := BitVec.toNat <| (BitVec.ofNat (Nat.size x) x).ctz
--
--def popc (x : Nat) : Nat
--  := BitVec.toNat <| (BitVec.ofNat (Nat.size x) x).cpop

def ctz (x : Nat) : Nat
  := if x = 0
    then 0
    else if x % 2 = 0
      then 1 + ctz (x >>> 1)
      else 0
-- so apparently this was only needed for x_zero? : x == 0
--  -- we need to prove this terminates
--  decreasing_by
--    -- Nat.div_lt_self works, just map to div power of 2
--    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
--    -- x_zero? needs massaging
--    rw [beq_iff_eq, <-ne_eq] at x_zero?
--    exact Nat.div_lt_self
--      (Nat.pos_iff_ne_zero.mpr x_zero?)
--      (by norm_num)

def popc (x : Nat) : Nat
  := if x = 0
    then 0
    else 1 + popc (x >>> 1)
-- so apparently this was only needed for x_zero? : x == 0
--  -- we need to prove this terminates
--  decreasing_by
--    -- Nat.div_lt_self works, just map to div power of 2
--    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
--    -- x_zero? needs massaging
--    rw [beq_iff_eq, <-ne_eq] at x_zero?
--    exact Nat.div_lt_self
--      (Nat.pos_iff_ne_zero.mpr x_zero?)
--      (by norm_num)


-- some useful things about ctz and popc
lemma ctz_odd_zero {x : Nat} (x_odd : Odd x)
  : ctz x = 0
  := by
    unfold ctz
    -- odd implies nezero
    have x_nezero
      := by
        have h := Odd.pos x_odd
        rw [Nat.pos_iff_ne_zero] at h
        exact h
    -- simplify
    simp only [
      x_nezero,
      ↓reduceIte,
      ite_eq_right_iff,
      Nat.add_eq_zero_iff,
      one_ne_zero,
      false_and,
      imp_false,
      Nat.mod_two_not_eq_zero]
    -- one definition of odd
    rw [<-Nat.odd_iff]
    exact x_odd

lemma ctz_even_pos {x : Nat} (x_nezero : x ≠ 0) (x_even : Even x)
  : 0 < ctz x
  := by
    unfold ctz
    -- this requires nonzero because we've defined ctz(0)=0 (arguably
    -- this is wrong, ctz(0) is technically undefined)
    --
    -- simplify
    simp only [
      x_nezero,
      ↓reduceIte]
    -- one definition of even
    simp only [<-Nat.even_iff, x_even]
    -- simplify
    simp only [
      ↓reduceIte,
      add_pos_iff,
      Order.lt_one_iff,
      true_or]

lemma ctz_add_one_eq_ctz_two_mul {x : Nat} (x_nezero : x ≠ 0)
  : ctz x + 1 = ctz (2*x)
  := by
    -- split even/odd
    if x_odd? : Odd x
    then
      -- we can use ctz_odd_zero here
      rw [ctz_odd_zero x_odd?]
      -- unfold ctz and simplify
      unfold ctz
      simp only [
        zero_add,
        mul_eq_zero,
        OfNat.ofNat_ne_zero,
        x_nezero,
        or_self,
        ↓reduceIte,
        Nat.mul_mod_right,
        Nat.left_eq_add]
      -- we now just have ctz ((2*x) >>> 1) = 0
      rw [Nat.shiftRight_eq_div_pow (n := 1)]
      simp only [
        pow_one,
        ne_eq,
        OfNat.ofNat_ne_zero,
        not_false_eq_true,
        mul_div_cancel_left₀]
      -- which again trivializes since x is odd
      exact ctz_odd_zero x_odd?
    else
      rw [Nat.not_odd_iff_even] at x_odd?
      -- unfold rhs ctz
      conv => rhs ; unfold ctz
      -- rw rhs to match the left
      simp only [
        mul_eq_zero,
        OfNat.ofNat_ne_zero,
        x_nezero,
        or_self,
        ↓reduceIte,
        Nat.mul_mod_right]
      -- again we have ctz ((2*x) >>> 1)
      rw [Nat.shiftRight_eq_div_pow (n := 1)]
      simp only [
        pow_one,
        ne_eq,
        OfNat.ofNat_ne_zero,
        not_false_eq_true,
        mul_div_cancel_left₀,
        Nat.add_comm]

lemma even_nezero_gt_one
    {x : Nat} (x_nezero : x ≠ 0) (x_even : Even x)
  : 1 < x
  := by
    -- x_nezero and x_even also implies x_neone
    have x_neone : x ≠ 1
      := by
        -- there's probably a simpler way to do this, but eh
        by_contra x_eqone
        absurd x_even
        rw [x_eqone]
        exact Nat.not_even_one
    -- which implies x > 1
    rw [Nat.one_lt_iff_ne_zero_and_ne_one]
    exact ⟨x_nezero, x_neone⟩

lemma ctz_even_eq_ctz_div_two_add_one
    {x : Nat} (x_nezero : x ≠ 0) (x_even : Even x)
  : ctz x = ctz (x/2) + 1
  := by
    -- can we just cram ctz_add_one_eq_ctz_two_mul into this?
    rw [ctz_add_one_eq_ctz_two_mul
      (x := x/2)
      (x_nezero := by
        refine Nat.div_ne_zero_iff.mpr ⟨?_, ?_⟩
        . norm_num
        . exact even_nezero_gt_one x_nezero x_even)]
    -- we can! now just simplify ctz (2*(x/2))
    rw [Nat.two_mul_div_two_of_even x_even]


-- some useful things about ctz sums
def ctz_sum (n : Nat) : Nat
  := ∑ i ∈ Finset.Ico 1 n, (ctz i + 1)

lemma succ_floorDiv_two_of_even {a : Nat} (even : Even a)
  : (a + 1)⌊/⌋2 = a⌊/⌋2
  := by
    rw [Nat.floorDiv_eq_div]
    -- Nat.succ_div_of_mod_ne_zero does most of the work here
    refine Nat.succ_div_of_not_dvd ?_
    have odd_succ := Even.add_one even
    exact Odd.not_two_dvd_nat odd_succ

lemma succ_floorDiv_two_of_odd {a : Nat} (odd : Odd a)
  : (a + 1)⌊/⌋2 = a⌊/⌋2 + 1
  := by
    rw [Nat.floorDiv_eq_div]
    -- Nat.succ_div_of_dvd does most of the work here
    refine Nat.succ_div_of_dvd ?_
    have even_succ := Odd.add_one odd
    exact Even.two_dvd even_succ

lemma floorDiv_ceilDiv_two_eq {a : Nat}
  : a⌊/⌋2 + a⌈/⌉2 = a
  := by
    rw [Nat.floorDiv_eq_div, Nat.ceilDiv_eq_add_pred_div]
    rw [Nat.add_one_sub_one]
    -- Nat.add_div is very close to what we want, just plug in a, b, c
    -- and massage a little bit
    have add_div_two
      : (a + a + 1)/2 = a/2 + (a + 1)/2
      := by
        have h := Nat.add_div (a := a) (b := a + 1) (c := 2) (by norm_num)
        simp only [
          Nat.mod_two_add_succ_mod_two,
          Nat.not_ofNat_le_one,
          ↓reduceIte,
          add_zero] at h
        exact h
    rw [<-add_div_two]
    rw [<-Nat.two_mul, Nat.mul_add_div (by norm_num)]
    simp only [Nat.reduceDiv, add_zero]

lemma ceilDiv_floorDiv_two_eq {a : Nat}
  : a⌈/⌉2 + a⌊/⌋2 = a
  := by
    -- flip
    rw [Nat.add_comm]
    exact floorDiv_ceilDiv_two_eq

lemma ceilDiv_two_sub_one_eq_sub_one_floorDiv_two {a : Nat}
  : a⌈/⌉2 - 1 = (a - 1)⌊/⌋2
  := by
    -- mostly just proving this one for myself
    rw [Nat.floorDiv_eq_div, Nat.ceilDiv_eq_add_pred_div]
    simp only [Nat.add_one_sub_one]
    -- zero is a special case
    if a_zero? : a = 0 then
      simp only [
        a_zero?,
        zero_add,
        Nat.reduceDiv,
        zero_tsub,
        Nat.zero_div]
    else
    calc (a + 1)/2 - 1
      _ = (a + 1 - 1 + 1)/2 - 1 := by rw [Nat.add_sub_cancel]
      _ = (a - 1 + 2)/2 - 1
        := by
          rw [Nat.sub_add_comm
            (by
              rw [
                Nat.succ_le_iff,
                Nat.pos_iff_ne_zero]
              exact a_zero?)]
      _ = (a - 1)/2 + 1 - 1     := by rw [Nat.add_div_right _ (by norm_num)]
      _ = (a - 1)/2             := by norm_num

lemma ceilDiv_two_eq_add_one_floorDiv_two {a : Nat}
  : a⌈/⌉2 = (a + 1)⌊/⌋2
  := by
    -- mostly just proving this one for myself
    rw [Nat.floorDiv_eq_div, Nat.ceilDiv_eq_add_pred_div]
    rw [Nat.add_one_sub_one]

lemma add_one_floorDiv_eq_sub_one_floorDiv_two {a : Nat} (a_nezero : a ≠ 0)
  : (a + 1)⌊/⌋2 = (a - 1)⌊/⌋2 + 1
  := by
    -- mostly just proving this one for myself
    rw [Nat.floorDiv_eq_div, Nat.floorDiv_eq_div]
    calc (a + 1)/2
      _ = (a + 1 - 1 + 1)/2 := by rw [Nat.add_sub_cancel]
      _ = (a - 1 + 2)/2
        := by
          rw [Nat.sub_add_comm
            (by
              rw [
                Nat.succ_le_iff,
                Nat.pos_iff_ne_zero]
              exact a_nezero)]
      _ = (a - 1)/2 + 1     := by rw [Nat.add_div_right _ (by norm_num)]

lemma floorDiv_floorDiv_two_eq_sub_one {a : Nat}
  : a⌊/⌋2 + (a - 1)⌊/⌋2 = a - 1
  := by
    rw [<-ceilDiv_two_sub_one_eq_sub_one_floorDiv_two]
    if a_zero? : a = 0 then
      simp only [
        a_zero?,
        zero_floorDiv,
        zero_ceilDiv,
        zero_tsub,
        add_zero]
    else
    rw [<-Nat.add_sub_assoc
      (by
        rw [
          Nat.succ_le_iff,
          Nat.pos_iff_ne_zero]
        rw [Nat.ceilDiv_eq_add_pred_div]
        simp only [
          Nat.add_one_sub_one,
          ne_eq,
          Nat.div_eq_zero_iff,
          OfNat.ofNat_ne_zero,
          Order.lt_two_iff,
          add_le_iff_nonpos_left,
          nonpos_iff_eq_zero,
          false_or]
        exact a_zero?)]
    rw [floorDiv_ceilDiv_two_eq]

lemma floorDiv_floorDiv_two_eq {a : Nat}
  : a⌊/⌋2 + (a + 1)⌊/⌋2 = a
  := by
    -- the above lemmas do most of the work
    rw [<-ceilDiv_two_eq_add_one_floorDiv_two]
    exact floorDiv_ceilDiv_two_eq

lemma floorDiv_floorDiv_add_one_two_eq {a : Nat} (a_nezero : a ≠ 0)
  : a⌊/⌋2 + (a - 1)⌊/⌋2 + 1 = a
  := by
    -- the above lemmas do most of the work
    rw [
      Nat.add_assoc,
      <-add_one_floorDiv_eq_sub_one_floorDiv_two a_nezero]
    rw [<-ceilDiv_two_eq_add_one_floorDiv_two]
    exact floorDiv_ceilDiv_two_eq

lemma floorDiv_two_lt_succ_of_lt {a : Nat} {b : Nat} (a_lt_b : a < b)
  : a⌊/⌋2 < (b + 1)⌊/⌋2
  := by
    simp only [Nat.floorDiv_eq_div]
    calc a/2
      _ < a/2 + 1   := by apply Nat.lt_succ_self
      _ = (a + 2)/2 := by rw [<-Nat.add_div_right _ (by norm_num)]
      _ ≤ (b + 1)/2
        := by
          refine Nat.div_le_div_right ?_
          exact Nat.add_le_add_right a_lt_b 1

lemma card_Ico_odd_eq_half {n : Nat}
  : #({i ∈ Finset.Ico 1 n | Odd i} : Finset Nat) = n⌊/⌋2
  -- proof by induction
  := by induction n with
    -- zero trivializes
    | zero
      =>
        simp only [
          zero_le,
          Finset.Ico_eq_empty_of_le,
          Finset.filter_empty,
          Finset.card_empty,
          zero_floorDiv]
    -- prove successor
    | succ n' ih
      =>
        if n'_zero? : n' = 0 then
          simp only [
            n'_zero?,
            zero_add,
            Std.le_refl,
            Finset.Ico_eq_empty_of_le,
            Finset.filter_empty,
            Finset.card_empty,
            Nat.floorDiv_eq_div,
            Nat.reduceDiv]
        else
        -- rewrite into a Finset insert
        rw [
          Nat.Ico_succ_right_eq_insert_Ico
            (b := n')
            (by
              have h := n'_zero?
              rw [<-ne_eq, <-Nat.one_le_iff_ne_zero] at h
              exact h)]
        rw [Finset.filter_insert]
        -- split on odd vs even
        split_ifs with odd?
        . -- if n' is odd, +1/2 increments to n'/2 + 1
          simp only [
            Finset.mem_filter,
            Finset.mem_Ico,
            lt_self_iff_false,
            and_false,
            false_and,
            not_false_eq_true,
            Finset.card_insert_of_notMem]
          rw [succ_floorDiv_two_of_odd odd?]
          -- cancel the +1s
          rw [Nat.add_right_cancel_iff]
          exact ih
        . -- if n' is even, +1/2 doesn't change n'/2
          push Not at odd?
          rw [succ_floorDiv_two_of_even odd?]
          exact ih

-- tries to avoid division
lemma card_Ico_odd_eq_half' {n : Nat}
  : #({i ∈ Finset.Ico 1 (2*n) | Odd i} : Finset Nat) = n
  -- proof by induction
  := by induction n with
    -- zero trivializes
    | zero
      =>
        simp only [
          mul_zero,
          zero_le,
          Finset.Ico_eq_empty_of_le,
          Finset.filter_empty,
          Finset.card_empty]
    -- prove successor
    | succ n' ih
      =>
        -- zero trivializes
        if n'_zero? : n' = 0 then
          simp only [
            n'_zero?,
            zero_add,
            mul_one,
            Nat.Ico_succ_singleton,
            Finset.filter_singleton,
            odd_one,
            ↓reduceIte,
            Finset.card_singleton]
        else
        -- nezero implies pos, useful for linarith
        have n'_pos :=  Nat.pos_iff_ne_zero.mpr n'_zero?
        -- rw this to Finset.Ico 1 (2*n' + 1 + 1)
        calc #{i ∈ Finset.Ico 1 (2*(n'+1)) | Odd i}
          _ = #{i ∈ Finset.Ico 1 (2*n'+2) | Odd i}
            := by rw [mul_add, mul_one]
          _ = #{i ∈ Finset.Ico 1 (2*n'+1+1) | Odd i}
            := by norm_num
        -- rewrite into Finset insert insert
        rw [
          Nat.Ico_succ_right_eq_insert_Ico (b := 2*n'+1) (by linarith),
          Nat.Ico_succ_right_eq_insert_Ico (b := 2*n') (by linarith)]
        -- rw only one layer of filter_insert (or split_ifs gets confused)
        rw [Finset.filter_insert]
        -- split on odd vs even
        split_ifs with n'_odd?
        . -- if n' is odd
          -- succ n' is even
          have n''_odd? := Nat.odd_add_one.mp n'_odd?
          push Not at n''_odd?
          -- simplify
          --
          -- note this needed Nat.Ico_succ_right_eq_insert_Ico and
          -- -Finset.insert_right_Ico to find a solution
          simp only [
            Finset.filter_insert,
            Nat.not_odd_iff_even.mpr n''_odd?,
            ↓reduceIte,
            Finset.mem_filter,
            Finset.mem_Ico,
            le_add_iff_nonneg_left,
            zero_le,
            add_lt_iff_neg_left,
            not_lt_zero,
            and_false,
            n'_odd?,
            and_true,
            not_false_eq_true,
            Finset.card_insert_of_notMem,
            Nat.add_right_cancel_iff]
          exact ih
        . -- if n' is even
          push Not at n'_odd?
          -- succ n' is odd
          have n''_odd? := Nat.even_add_one.mp n'_odd?
          push Not at n''_odd?
          -- simplify
          --
          -- note this needed Nat.Ico_succ_right_eq_insert_Ico and
          -- -Finset.insert_right_Ico to find a solution
          simp only [
            Finset.filter_insert,
            n''_odd?,
            ↓reduceIte,
            Finset.mem_filter,
            Finset.mem_Ico,
            lt_self_iff_false,
            and_false,
            and_true,
            not_false_eq_true,
            Finset.card_insert_of_notMem,
            Nat.add_right_cancel_iff]
          exact ih

-- tries to avoid division, slight variant
lemma card_Ico_odd_eq_half'' {n : Nat}
  : #({i ∈ Finset.Ico 1 (2*n+1) | Odd i} : Finset Nat) = n
  -- proof by induction
  := by induction n with
    -- zero trivializes
    | zero
      =>
        simp only [
          mul_zero,
          zero_add,
          Std.le_refl,
          Finset.Ico_eq_empty_of_le,
          Finset.filter_empty,
          Finset.card_empty]
    -- prove successor
    | succ n' ih
      =>
        -- rw this to Finset.Ico 1 (2*n' + 1 + 1 + 1)
        calc #{i ∈ Finset.Ico 1 (2*(n'+1)+1) | Odd i}
          _ = #{i ∈ Finset.Ico 1 (2*n'+3) | Odd i}
            := by rw [mul_add, mul_one, add_assoc, two_add_one_eq_three]
          _ = #{i ∈ Finset.Ico 1 (2*n'+1+1+1) | Odd i}
            := by norm_num
        -- rewrite into Finset insert insert
        rw [
          Nat.Ico_succ_right_eq_insert_Ico (b := 2*n'+2) (by linarith),
          Nat.Ico_succ_right_eq_insert_Ico (b := 2*n'+1) (by linarith)]
        -- rw only one layer of filter_insert (or split_ifs gets confused)
        rw [Finset.filter_insert]
        -- split on odd vs even
        split_ifs with n'_odd?
        . -- if n' is odd
          -- succ n' is even
          have n''_odd? := Nat.odd_add_one.mp n'_odd?
          push Not at n''_odd?
          -- simplify
          --
          -- note this needed Nat.Ico_succ_right_eq_insert_Ico and
          -- -Finset.insert_right_Ico to find a solution
          simp only [
            Finset.filter_insert,
            Nat.not_odd_iff_even.mpr n''_odd?,
            ↓reduceIte,
            Finset.mem_filter,
            Finset.mem_Ico,
            le_add_iff_nonneg_left,
            zero_le,
            Order.lt_add_one_iff,
            add_le_iff_nonpos_right,
            nonpos_iff_eq_zero,
            OfNat.ofNat_ne_zero,
            and_false,
            n'_odd?,
            and_true,
            not_false_eq_true,
            Finset.card_insert_of_notMem,
            Nat.add_right_cancel_iff]
          exact ih
        . -- if n' is even
          push Not at n'_odd?
          -- succ n' is odd
          have n''_odd? := Nat.even_add_one.mp n'_odd?
          push Not at n''_odd?
          -- simplify
          --
          -- note this needed Nat.Ico_succ_right_eq_insert_Ico and
          -- -Finset.insert_right_Ico to find a solution
          simp only [
            Finset.filter_insert,
            n''_odd?,
            ↓reduceIte,
            Finset.mem_filter,
            Finset.mem_Ico,
            le_add_iff_nonneg_left,
            zero_le,
            lt_self_iff_false,
            and_false,
            and_true,
            not_false_eq_true,
            Finset.card_insert_of_notMem,
            Nat.add_right_cancel_iff]
          exact ih

lemma card_Ico_even_eq_half'' {n : Nat}
  : #({i ∈ Finset.Ico 1 n | Even i} : Finset Nat) = n⌈/⌉2 - 1
  -- prove this using card_Ico_odd_eq_half cause I don't want to prove
  -- all that again
  := by
    -- conveniently, zero truncates to zero
    if n_zero? : n = 0 then
      rw [Nat.ceilDiv_eq_add_pred_div]
      simp only [
        n_zero?,
        zero_le,
        Finset.Ico_eq_empty_of_le,
        Finset.filter_empty,
        Finset.card_empty,
        zero_add,
        Nat.add_one_sub_one,
        Nat.reduceDiv,
        zero_tsub]
    else
    -- add n/2 to both sides
    rw [<-Nat.add_right_cancel_iff (n := n⌊/⌋2)]
    -- rw n/2 + n/2 to n
    rw [<-Nat.sub_add_comm
      (by
        rw [Nat.ceilDiv_eq_add_pred_div]
        rw [Nat.one_le_div_iff (by norm_num)]
        simp only [
          Nat.add_one_sub_one,
          Nat.reduceLeDiff]
        rw [
          Nat.succ_le_iff,
          Nat.pos_iff_ne_zero,
          ne_eq]
        exact n_zero?)]
    rw [ceilDiv_floorDiv_two_eq]
    -- rw card_Ico_odd_eq_half
    rw [<-card_Ico_odd_eq_half]
    simp only [<-Nat.not_even_iff_odd]
    -- Finset.card_filter_add_card_filter_not merges these
    rw [Finset.card_filter_add_card_filter_not Even]
    rw [Nat.card_Ico]

lemma card_Ico_even_eq_half {n : Nat}
  : #({i ∈ Finset.Ico 1 n | Even i} : Finset Nat) = (n - 1)⌊/⌋2
  -- prove this using card_Ico_odd_eq_half cause I don't want to prove
  -- all that again
  := by
    -- add n/2 to both sides
    rw [<-Nat.add_right_cancel_iff (n := n⌊/⌋2)]
    conv => rhs ; rw [Nat.add_comm]
    -- rw n⌊/⌋2 (n - 1)⌊/⌋2 to n - 1
    rw [floorDiv_floorDiv_two_eq_sub_one]
    -- rw card_Ico_odd_eq_half
    rw [<-card_Ico_odd_eq_half]
    simp only [<-Nat.not_even_iff_odd]
    -- Finset.card_filter_add_card_filter_not merges these
    rw [Finset.card_filter_add_card_filter_not Even]
    rw [Nat.card_Ico]

-- tries to avoid division
lemma card_Ico_even_eq_half' {n : Nat}
  : #({i ∈ Finset.Ico 1 (2*n) | Even i} : Finset Nat) = n - 1
  -- prove this using card_Ico_odd_eq_half' cause I don't want to prove
  -- all that again
  := by
    -- zero trivializes
    if n_zero? : n = 0 then
      simp only [
        n_zero?,
        mul_zero,
        zero_le,
        Finset.Ico_eq_empty_of_le,
        Finset.filter_empty,
        Finset.card_empty,
        zero_tsub]
    else
    -- add n to both sides
    rw [<-Nat.add_right_cancel_iff (n := n)]
    -- rw n - 1 + n to 2*n - 1
    conv => rhs ; rw [
      <-Nat.sub_add_comm (Nat.pos_iff_ne_zero.mpr n_zero?),
      <-two_mul]
    -- rw card_Ico_odd_eq_half
    conv => lhs ; rhs ; rw [
      <-card_Ico_odd_eq_half' (n := n)]
    simp only [<-Nat.not_even_iff_odd]
    -- Finset.card_filter_add_card_filter_not merges these
    rw [Finset.card_filter_add_card_filter_not Even]
    rw [Nat.card_Ico]


-- we finally reach the more interesting ctz lemmas

-- sum zero ctzs is zero
@[simp]
lemma ctz_sum_zero
  : ctz_sum 0 = 0
  := by
    unfold ctz_sum
    simp only [zero_le, Finset.Ico_eq_empty_of_le, Finset.sum_empty]

-- sum of odd ctzs is just n/2
lemma ctz_sum_odd_eq_half (n : Nat)
  : ∑ i ∈ Finset.Ico 1 n with Odd i, (ctz i + 1) = n⌊/⌋2
  := by
    -- simplify to half sum of constant
    rw [Finset.sum_filter]
    conv => lhs ; arg 2 ; ext i ; calc
        if Odd i then ctz i + 1 else 0
      _ = if Odd i then 1 else 0
        := by
          split_ifs with odd?
          . rw [ctz_odd_zero odd?]
          . rfl
    -- solve half sum of constant
    simp only [Finset.sum_boole, Nat.cast_id]
    exact card_Ico_odd_eq_half

-- sum of odd ctzs is just n/2
--
-- this tries to avoid division
lemma ctz_sum_odd_eq_half' (n : Nat)
  : ∑ i ∈ Finset.Ico 1 (2*n) with Odd i, (ctz i + 1) = n
  := by
    -- simplify to sum of constant
    rw [Finset.sum_filter]
    conv => lhs ; arg 2 ; ext i ; calc
        if Odd i then ctz i + 1 else 0
      _ = if Odd i then 1 else 0
        := by
          split_ifs with odd?
          . rw [ctz_odd_zero odd?]
          . rfl
    -- solve half sum of constant
    simp only [Finset.sum_boole, Nat.cast_id]
    exact card_Ico_odd_eq_half'

-- sum of even ctzs can be shifted right at least once
lemma ctz_sum_even_eq_ctz_sum (n : Nat)
  : ∑ i ∈ Finset.Ico 1 n with Even i, (ctz i + 1)
    = (n - 1)⌊/⌋2 + ∑ i ∈ Finset.Ico 1 ((n + 1)⌊/⌋2), (ctz i + 1)
  := by
    -- first split the ctz and +1
    rw [Finset.sum_add_distrib]
    -- shift all the ctzs over one
    have ctz_sum_even_shift
      : ∑ i ∈ Finset.Ico 1 n with Even i, ctz i
        = ∑ i ∈ Finset.Ico 1 ((n + 1)⌊/⌋2), (ctz i + 1)
      := by
        -- technically different i here, so prove via bijection
        refine Finset.sum_nbij (·⌊/⌋2) ?_ ?_ ?_ ?_
        . -- show i/2 is in Finset.Ico 1 (n/2)
          intro i i_mem
          rw [Finset.mem_filter, Finset.mem_Ico] at i_mem
          obtain ⟨⟨i_ge_one, i_lt_n⟩, i_even⟩ := i_mem
          have i_ne_zero := i_ge_one
            |> Nat.succ_le_iff.mp
            |> pos_iff_ne_zero.mp
          -- handled by Finset.mem_Ico
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          . -- 1 <= i/2
            by_contra h
            push Not at h
            simp only [
              Nat.floorDiv_eq_div,
              Order.lt_one_iff,
              Nat.div_eq_zero_iff,
              OfNat.ofNat_ne_zero,
              Order.lt_two_iff,
              false_or] at h
            -- we now have i <= 1, which is absurd since i > 1
            absurd h
            push Not
            exact even_nezero_gt_one i_ne_zero i_even
          . -- i/2 < (n+1)/2
            simp only [Nat.floorDiv_eq_div]
            exact floorDiv_two_lt_succ_of_lt i_lt_n
        . -- show i/2 i injective
          intro i i_mem i' i'_mem i_inj_i'
          simp only [
            Finset.coe_filter,
            Finset.mem_Ico,
            Set.mem_ofPred_eq] at i_mem i'_mem
          obtain ⟨⟨i_ge_one, i_lt_n⟩, i_even⟩ := i_mem
          obtain ⟨⟨i'_ge_one, i'_lt_n⟩, i'_even⟩ := i'_mem
          -- both i and i' are even, so i/2 = i'/2 implies i = i'
          simp only [Nat.floorDiv_eq_div] at i_inj_i'
          rw [<-Nat.mul_left_cancel_iff (n := 2) (by norm_num)] at i_inj_i'
          rw [
            Nat.two_mul_div_two_of_even i_even,
            Nat.two_mul_div_two_of_even i'_even] at i_inj_i'
          exact i_inj_i'
        . -- show i/2 i surjective
          intro i' i'_mem
          simp only [
            Nat.floorDiv_eq_div,
            Finset.coe_Ico,
            Set.mem_Ico] at i'_mem
          obtain ⟨i'_ge_one, i'_lt_n_succ_div_two⟩ := i'_mem
          simp only [
            Nat.floorDiv_eq_div,
            Finset.coe_filter,
            Finset.mem_Ico,
            Set.mem_image,
            Set.mem_ofPred_eq]
          -- use 2*i'
          use 2*i'
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          . -- show 1 <= 2*i'
            rw [<-ge_iff_le]
            calc 2*i'
              _ ≥ i' := by
                apply Nat.le_mul_of_pos_left i' (by norm_num)
            exact i'_ge_one
          . -- show 2*i' < n
            -- first rw h to 2*n < 2*((n+1)/2)
            have h := i'_lt_n_succ_div_two
            rw [<-mul_lt_mul_iff_right₀ (a := 2) (by norm_num)] at h
            -- split on even/odd
            if n_even? : Even n then
              -- if even, rw 2*((n+1)/2) to 2*(n/2) and cancel to n
              rw [
                <-Nat.floorDiv_eq_div,
                succ_floorDiv_two_of_even n_even?] at h
              rw [
                Nat.floorDiv_eq_div,
                Nat.two_mul_div_two_of_even n_even?] at h
              exact h
            else
              push Not at n_even?
              --have h := i'_lt_n_succ_div_two
              --rw [
              --  <-Nat.floorDiv_eq_div,
              --  succ_floorDiv_two_of_odd n_even?,
              --  Nat.floorDiv_eq_div] at h
              --
              -- if odd, rw 2*((n+1)/2) to 2*(n/2)+2 and cancel to n+1
              rw [
                <-Nat.floorDiv_eq_div,
                succ_floorDiv_two_of_odd n_even?] at h
              rw [Nat.floorDiv_eq_div] at h
              conv at h => rhs ; calc 2*(n/2 + 1)
                _ = 2*(n/2) + 2     := by simp only [Nat.mul_add, mul_one]
                _ = 2*(n/2) + 1 + 1 := by norm_num
                _ = n + 1
                  := by rw [Nat.two_mul_div_two_add_one_of_odd n_even?]
              -- this is not enough, but n odd also gives us n != 2*i
              refine lt_of_le_of_ne ?_ ?_
              . -- 2*i' <= n
                rw [<-Nat.lt_succ_iff]
                exact h
              . -- 2*i' != n
                -- if n = 2*i', n is even
                by_contra two_i'_eq_n
                absurd even_two_mul i'
                push Not
                rw [two_i'_eq_n]
                -- but n is odd
                exact n_even?
          . -- show 2*i' is even
            apply even_two_mul
          . -- show 2*i'/2 = i'
            exact Nat.mul_div_cancel_left i' (by norm_num)
        . -- show ctz i = ctz i/2 + 1
          intro i i_mem
          rw [Finset.mem_filter, Finset.mem_Ico] at i_mem
          obtain ⟨⟨i_ge_one, i_lt_n⟩, i_even⟩ := i_mem
          have i_ne_zero := i_ge_one
            |> Nat.succ_le_iff.mp
            |> pos_iff_ne_zero.mp
          -- ctz_even_eq_ctz_div_two_add_one now works
          rw [Nat.floorDiv_eq_div]
          exact ctz_even_eq_ctz_div_two_add_one i_ne_zero i_even
    -- and add the sum of 1s
    have ctz_sum_even_const
      : ∑ i ∈ Finset.Ico 1 n with Even i, 1 = (n - 1)⌊/⌋2
      := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        exact card_Ico_even_eq_half
    -- plug in and massage
    rw [ctz_sum_even_shift, ctz_sum_even_const]
    conv => lhs ; rw [Nat.add_comm]

-- sum of even ctzs can be shifted right at least once
--
-- this tries to avoid division
lemma ctz_sum_even_eq_ctz_sum' (n : Nat)
  : ∑ i ∈ Finset.Ico 1 (2*n) with Even i, (ctz i + 1)
    = n-1 + ∑ i ∈ Finset.Ico 1 n, (ctz i + 1)
  := by
    -- first split the ctz and +1
    rw [Finset.sum_add_distrib]
    -- shift all the ctzs over one
    have ctz_sum_even_shift
      : ∑ i ∈ Finset.Ico 1 (2*n) with Even i, ctz i
        = ∑ i ∈ Finset.Ico 1 n, (ctz i + 1)
      := by
        -- technically different i here, so prove via bijection
        refine Finset.sum_nbij (·/2) ?_ ?_ ?_ ?_
        . -- show i/2 is in Finset.Ico 1 n
          intro i i_mem
          rw [Finset.mem_filter, Finset.mem_Ico] at i_mem
          obtain ⟨⟨i_ge_one, i_lt_two_n⟩, i_even⟩ := i_mem
          have i_ne_zero := i_ge_one
            |> Nat.succ_le_iff.mp
            |> pos_iff_ne_zero.mp
          -- handled by Finset.mem_Ico
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          . -- 1 <= i/2
            by_contra h
            push Not at h
            simp only [
              Order.lt_one_iff,
              Nat.div_eq_zero_iff,
              OfNat.ofNat_ne_zero,
              Order.lt_two_iff,
              false_or] at h
            -- we now have i <= 1, which is absurd since i > 1
            absurd h
            push Not
            exact even_nezero_gt_one i_ne_zero i_even
          . -- i/2 < n
            rw [<-mul_lt_mul_iff_right₀ (a := 2) (by norm_num)]
            rw [Nat.two_mul_div_two_of_even i_even]
            exact i_lt_two_n
        . -- show i/2 i injective
          intro i i_mem i' i'_mem i_inj_i'
          simp only [
            Finset.coe_filter,
            Finset.mem_Ico,
            Set.mem_ofPred_eq] at i_mem i'_mem
          obtain ⟨⟨i_ge_one, i_lt_two_n⟩, i_even⟩ := i_mem
          obtain ⟨⟨i'_ge_one, i'_lt_two_n⟩, i'_even⟩ := i'_mem
          -- both i and i' are even, so i/2 = i'/2 implies i = i'
          rw [<-Nat.mul_left_cancel_iff (n := 2) (by norm_num)] at i_inj_i'
          rw [
            Nat.two_mul_div_two_of_even i_even,
            Nat.two_mul_div_two_of_even i'_even] at i_inj_i'
          exact i_inj_i'
        . -- show i/2 i surjective
          intro i' i'_mem
          simp only [
            Finset.coe_Ico,
            Set.mem_Ico] at i'_mem
          obtain ⟨i'_ge_one, i'_lt_n⟩ := i'_mem
          simp [
            Finset.coe_filter,
            Finset.mem_Ico,
            Set.mem_image,
            Set.mem_ofPred_eq]
          use 2*i'
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          . -- 1 <= 2*i'
            linarith
          . -- 2*i' < 2*n
            simp only [Order.lt_two_iff, zero_le, mul_lt_mul_iff_right₀]
            exact i'_lt_n
          . -- Even 2*i'
            exact even_two_mul i'
          . -- 2*i'/2 = i'
            exact Nat.mul_div_right _ (by norm_num)
        . -- show ctz i = ctz i/2 + 1
          intro i i_mem
          rw [Finset.mem_filter, Finset.mem_Ico] at i_mem
          obtain ⟨⟨i_ge_one, i_lt_two_n⟩, i_even⟩ := i_mem
          have i_ne_zero := i_ge_one
            |> Nat.succ_le_iff.mp
            |> pos_iff_ne_zero.mp
          -- ctz_even_eq_ctz_div_two_add_one now works
          exact ctz_even_eq_ctz_div_two_add_one i_ne_zero i_even
    ---- and add the sum of 1s
    have ctz_sum_even_const
      : ∑ i ∈ Finset.Ico 1 (2*n) with Even i, 1 = n - 1
      := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        exact card_Ico_even_eq_half'
    -- plug in and massage
    rw [ctz_sum_even_shift, ctz_sum_even_const]
    conv => lhs ; rw [Nat.add_comm]

-- we can construct ctz sums recursively layer by layer, eliminating
-- all odd i (ctz(i)=0) at each step
lemma ctz_sum_rec (n : Nat)
  : ctz_sum n = n-1 + ctz_sum ((n+1)⌊/⌋2)
  := by
    unfold ctz_sum
    rw [<-Finset.sum_filter_add_sum_filter_not _ Odd _]
    simp only [Nat.not_odd_iff_even]
    -- plug in and solve
    -- the above lemmas do most of the work
    rw [ctz_sum_odd_eq_half, ctz_sum_even_eq_ctz_sum]
    simp only [<-Nat.add_assoc, floorDiv_floorDiv_two_eq_sub_one]

-- we can construct ctz sums recursively layer by layer, eliminating
-- all odd i (ctz(i)=0) at each step
--
-- this tries to avoid division
lemma ctz_sum_rec' (n : Nat)
  : ctz_sum (2*n) = 2*n-1 + ctz_sum n
  := by
    -- zero trivializes
    if n_zero? : n = 0 then
      simp only [
        n_zero?,
        mul_zero,
        ctz_sum_zero,
        zero_tsub,
        add_zero]
    else
    unfold ctz_sum
    rw [<-Finset.sum_filter_add_sum_filter_not _ Odd _]
    simp only [Nat.not_odd_iff_even]
    -- plug in and solve
    -- the above lemmas do most of the work
    rw [ctz_sum_odd_eq_half', ctz_sum_even_eq_ctz_sum']
    --rw [<-Nat.add_assoc, <-two_mul]
    rw [
      <-Nat.add_assoc,
      <-Nat.add_sub_assoc (Nat.pos_iff_ne_zero.mpr n_zero?),
      <-two_mul]



-- -- -- proof ctz overhead converges to 2
-- -- --
-- -- --               n               n
-- -- -- aka lim (1/n) ∑(ctz(i) + 1) = ∑(1/(2^i)) = 2 
-- -- --     n->∞      i               i
-- -- --
-- -- theorem sum_ctz_converges (w : Nat)
-- --   : Filter.Tendsto
-- --     (fun n => (∑ i ∈ Finset.range n, (n : BitVec w).ctz + 1)/n)
-- --     Filter.atTop
-- --     --(𝓝 2#w)
-- --     (pure 2#w)
-- --   := by
-- --     trace_state
-- --     sorry
-- 
-- -- proof ctz overhead converges to 2
-- --
-- --               n               n
-- -- aka lim (1/n) ∑(ctz(i) + 1) = ∑(1/(2^i)) = 2 
-- --     n->∞      i               i
-- --
-- theorem sum_ctz_converges
--   : Filter.Tendsto
--     (fun n => (∑ i ∈ Finset.Icc 1 n, ctz i + 1)/n)
--     Filter.atTop
--     (𝓝 2)
--   := by
--     --- Finset.sum_filter_add_sum_filter_not
--     --trace_state
--     sorry
-- 
-- -- proof of relationship between ctz and popcount
-- --
-- --     n
-- -- aka ∑(ctz(i) + 1) = 2n - popcount(n)
-- --     i
-- --
-- theorem sum_ctz_eq_sub_popcount (n : Nat)
--   : ∑ i ∈ Finset.range n, ctz i + 1 = 2*n - popc n
--   := by
--     --unfold ctz BitVec.ctz
--     --trace_state
--     sorry
-- 
-- 
-- -- N = ∑(B - w/8 (ctz(i) + 1)) = Bn - w/8 (2n - popcount(n))

