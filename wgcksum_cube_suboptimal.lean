
module

import Mathlib

open Classical
open scoped Finset
open Polynomial

noncomputable section

--set_option pp.all true
--set_option pp.notation false -- good for unknown syntax
--set_option pp.numeralTypes true
set_option pp.funBinderTypes true
set_option pp.coercions.types true
--set_option pp.explicit true


-- our word-sized field
abbrev WordField (w : Nat) [NeZero w] [Fact (∃ n, w = 2^n)]
  : Type
  := GaloisField 2 w

-- some conveniences
namespace WordField

  -- WordField w is instance of Fintype
  instance {w : Nat} [NeZero w] [Fact (∃ n, w = 2^n)]
    : Fintype (WordField w) := Fintype.ofFinite (GaloisField 2 w)

  -- size of the field
  lemma card (w : Nat) [w_nezero : NeZero w] [Fact (∃ n, w = 2^n)]
    : Nat.card (WordField w) = 2^w
    := GaloisField.card 2 w w_nezero.out

  -- size of the universe
  lemma card_univ (w : Nat) [NeZero w] [Fact (∃ n, w = 2^n)]
    : #(Finset.univ : Finset (WordField w)) = Nat.card (WordField w)
    := by rw [Finset.card_univ, <-Nat.card_eq_fintype_card]

end WordField

-- w is implicit for rest of file
variable {w : Nat}
  [w_nezero : NeZero w]
  [w_word_sized : Fact (∃ n, w = 2^n)]

#check WordField


-- our permute function
def cube (x : WordField w) : WordField w
  := x^3

-- our core gcksum functions
def τg (τ : WordField w -> WordField w) (x : WordField w) : WordField w
  := τ x

def Δδ (τ : WordField w -> WordField w) (x Δc : WordField w) : WordField w
  := τ (x + Δc) - τ x


-- proof noop is trivial
theorem noop_trivial
  ---------------------------------------
  : ∀ g Δc : WordField w, Δδ id g Δc = Δc
  ---------------------------------------
  := by
    intro g Δc
    -- expand delta
    unfold Δδ
    -- simplify
    calc id (g + Δc) - id g
      _ = g + Δc - g  := by apply id_eq
      _ = Δc          := by apply add_sub_cancel_left

-- proof linear is trivial
theorem linear_trivial
    (τ : WordField w -> WordField w)
    [τ_linear : Fact (IsLinearMap (WordField w) τ)]
  ----------------------------------------
  : ∀ g Δc : WordField w, Δδ τ g Δc = τ Δc
  ----------------------------------------
  := by
    intro g Δc
    -- expand delta
    unfold Δδ
    -- simplify
    calc τ (g + Δc) - τ g
      _ = τ g + τ Δc - τ g := by rw [τ_linear.out.map_add]
      _ = τ Δc             := by ring

-- proof cube is non-trivial
theorem cube_nontrivial
  -----------------------------------------------------------------
  : ∀ g Δc : WordField w, Δδ cube g Δc = (g^2)*Δc + g*(Δc^2) + Δc^3
  -----------------------------------------------------------------
  := by
    intro g Δc
    -- unfold delta and cube
    unfold Δδ cube
    -- simplify
    calc (g + Δc)^3 - g^3
      _ = (g^2 + 2*g*Δc + Δc^2)*(g + Δc) - g^3
        := by ring
      _ = (g^3 + 2*(g^2)*Δc + g*(Δc^2)
          + (g^2)*Δc + 2*g*(Δc^2) + Δc^3) - g^3
        := by ring
      _ = (g^2)*Δc + g*(Δc^2) + Δc^3
          + 2*(g^2)*Δc + 2*g*Δc^2
        := by ring
      _ = (g^2)*Δc + g*(Δc^2) + Δc^3
        := by simp [CharTwo.two_eq_zero]



-- proof cube is suboptimal for τg(x) in GF(2^2^n)

-- x^e is optimal iff e is coprime with the order of the field's
-- multiplicative cycle
--
-- humorously, we do need the e != 0 condition, because while
-- τ(x)=x^0 collapses the field to {1}, #{1}=1 turns out to be
-- coprime with the multiplicative cycle of a 1-bit field!
-- {0,1}ˣ={1} => #({0,1}ˣ)=1
--
lemma pow_optimal_iff_coprime_mul (e : Nat) [e_nezero : NeZero e]
  : #({y | ∃ x, x^e = y} : Finset (WordField w)) = Nat.card (WordField w)
    <-> Nat.Coprime e (Nat.card (WordField w)ˣ)
  := by
    -- y=0 is a bit of a special case, but we can eliminate it
    have pow_eq_pow_nezero_add_one
      : #({y | ∃ x, x^e = y} : Finset (WordField w))
        = #({y | (∃ x, x^e = y) ∧ y ≠ 0} : Finset (WordField w)) + 1
      := by
        -- split at y=0 and simplify
        calc #({y | ∃ x, x^e = y} : Finset (WordField w))
          _ = #({y | (∃ x, x^e = y) ∧ y ≠ 0} : Finset (WordField w))
              + #({y | (∃ x, x^e = y) ∧ y = 0} : Finset (WordField w))
            := by rw [
              <-Finset.card_filter_add_card_filter_not (· = 0),
              Finset.filter_filter,
              Finset.filter_filter,
              Nat.add_comm]
        -- simplifying this gives us a set with
        -- one element
        conv => lhs ; rhs ; arg 1 ; calc
            ({y | (∃ x, x^e = y) ∧ y = 0} : Finset (WordField w))
          _ = ({0} : Finset (WordField w))
            := by
              -- simplify things
              ext y
              simp only [
                Finset.mem_filter,
                Finset.mem_univ,
                true_and,
                Finset.mem_singleton,
                and_iff_right_iff_imp]
              intro y_eqzero
              -- show 0^3 = 0
              use 0
              rw [zero_pow e_nezero.out]
              exact y_eqzero.symm
        rw [Finset.card_singleton]
    rw [pow_eq_pow_nezero_add_one]
    -- we also want to swap the +1 around, but this is kinda
    -- tricky with Nat truncating to zero, need to show pos
    rw [
      <-Nat.sub_one_add_one_eq_of_pos Nat.card_pos,
      Nat.add_right_cancel_iff]
    -- with y=0 eliminated, we can rewrite everything in
    -- terms of our multiplicative cycle
    have pow_nezero_eq_mul
      : #({y | (∃ x, x^e = y) ∧ y ≠ 0} : Finset (WordField w))
        = #({y | ∃ x, x^e = y} : Finset (WordField w)ˣ)
      := by
        -- we can show this via units equivalence
        rw [
          <-Finset.filter_filter,
          <-Finset.card_subtype (· ≠ 0)]
        refine Finset.card_equiv unitsEquivNeZero.symm ?_
        -- now we just need to prove bijectivity
        intro ⟨y, y_nezero⟩
        simp only [
          ne_eq,
          Finset.univ_filter_exists,
          Finset.mem_subtype,
          Finset.mem_image,
          Finset.mem_univ,
          true_and,
          unitsEquivNeZero_symm_apply]
        simp only [
          Units.ext_iff,
          Units.val_pow_eq_pow_val,
          Units.val_mk0]
        constructor
        . -- (∃ x : (WordField w), x^e = y)
          --   -> (∃ x : (WordField w)ˣ, ↑x^e = y)
          intro ⟨x, τx_eq_y⟩
          have x_nezero : x ≠ 0
            := by
              by_contra x_eqzero
              absurd τx_eq_y
              rw [x_eqzero, zero_pow e_nezero.out, Eq.comm]
              exact y_nezero
          use Units.mk0 x x_nezero
          exact τx_eq_y
        . -- (∃ x : (WordField w)ˣ, ↑x^e = y)
          --   -> (∃ x : (WordField w), x^e = y)
          intro ⟨x, τx_eq_y⟩
          use x.val
    rw [pow_nezero_eq_mul, <-Nat.card_units]
    -- it's useful to show this is equivalent to bijectivity
    have pow_optimal_iff_bijective
      : #({y | ∃ x, x^e = y} : Finset (WordField w)ˣ)
          = Nat.card (WordField w)ˣ
        <-> Function.Bijective (fun (x : (WordField w)ˣ) => x^e)
      := by
        simp only [
          Finset.univ_filter_exists,
          Nat.card_eq_fintype_card]
        rw [
          <-Finset.card_univ,
          Finset.card_image_iff,
          Finset.coe_univ,
          Set.injOn_univ]
        rw [Finite.injective_iff_bijective]
    -- optimal implies coprime
    have coprime_of_pow_optimal
      : #({y | ∃ x, x^e = y} : Finset (WordField w)ˣ)
          = Nat.card (WordField w)ˣ
        -> Nat.Coprime e (Nat.card (WordField w)ˣ)
      := by
        intro e_optimal
        -- assume the opposite
        by_contra not_coprime
        -- not coprime implies gcd ne 1, which means there
        -- exists a prime factor
        obtain ⟨p, p_prime, p_dvd_gcd⟩
          := Nat.exists_prime_and_dvd (
            by
              have h := not_coprime
              rw [Nat.coprime_iff_gcd_eq_one] at h
              rw [Nat.card_eq_fintype_card] at h
              exact h)
        obtain ⟨p_dvd_e, p_dvd_mul⟩
          := Nat.dvd_gcd_iff.mp p_dvd_gcd
        -- implying an element g of order p
        obtain ⟨g, g_orderof⟩
          := exists_prime_orderOf_dvd_card p
            (hp := ⟨p_prime⟩)
            (hdvd := p_dvd_mul)
        -- note this implies g != 1
        have g_ne_one : g ≠ 1
          := by
            by_contra g_eq_one
            absurd g_orderof
            rw [g_eq_one, orderOf_one, Eq.comm]
            exact p_prime.ne_one
        -- p divides e, therefore g^e = 1
        have g_pow_e_eq_one : g^e = 1
          := by
            have h := p_dvd_e
            rw [<-g_orderof, orderOf_dvd_iff_pow_eq_one] at h
            exact h
        -- of course, 1^e = 1
        have one_pow_e_eq_one : (1 : (WordField w)ˣ)^e = 1
          := by exact one_pow e
        -- which, if x^e is bijective, implies g = 1
        have g_eq_one : g = 1
          := by
            have h := g_pow_e_eq_one
            rw [<-one_pow_e_eq_one] at h
            have e_bijective := pow_optimal_iff_bijective.mp e_optimal
            apply e_bijective.1 at h
            exact h
        contradiction
    -- coprime implies optimal
    have pow_optimal_of_coprime
      : Nat.Coprime e (Nat.card (WordField w)ˣ)
        -> #({y | ∃ x, x^e = y} : Finset (WordField w)ˣ)
          = Nat.card (WordField w)ˣ
      := by
        intro e_coprime
        -- first show cardinality implies x^e bijective
        rw [pow_optimal_iff_bijective]
        -- which is only possible if e is coprime
        exact Nat.Coprime.pow_left_bijective e_coprime.symm
    exact ⟨coprime_of_pow_optimal, pow_optimal_of_coprime⟩

-- proof that a coprime (b - c) and a divides b implies a coprime c
lemma coprime_dvd_sub_of_coprime (a b c : Nat) (b_ge_c : b ≥ c)
  : Dvd.dvd a b -> Nat.Coprime a c -> Nat.Coprime a (b - c)
  := by
    intro a_dvd_b a_coprime_c
    -- coprime is equivalent to gcd a b = 1
    unfold Nat.Coprime
    -- Nat.gcd_sub_left_right_of_dvd does most of the work
    -- here, it's basically a proof of the above but in
    -- terms of gcd
    rw [Nat.gcd_sub_left_right_of_dvd a b_ge_c a_dvd_b]
    exact a_coprime_c

-- proof cube is suboptimal for τg(x) in GF(2^2^n)
--
-- assuming w > 1, otherwise 1^3=1 and 0^3=0
theorem cube_τg_suboptimal [w_gt_one : Fact (w > 1)]
  --------------------------------------------------------
  : ∃ τ : WordField w -> WordField w,
    #({y | ∃ x, τg cube x = y} : Finset (WordField w))
      < #({y | ∃ x, τg τ x = y} : Finset (WordField w))
  --------------------------------------------------------
  := by
    -- the identity function is 1->1, not great for Δδ(x), but
    -- works great here
    use id
    -- unfold things
    unfold τg cube
    -- the identity function is trivially 1->1
    rw [<-gt_iff_lt]
    calc #{y | ∃ x, id x = y}
      _ = #Finset.univ
        := by
          rw [Finset.univ_filter_exists]
          rw [Finset.image_id]
      _ = Nat.card (WordField w)
        := by apply WordField.card_univ
    rw [gt_iff_lt]
    -- this is equivalent to !=
    grw [Nat.lt_iff_le_and_ne, Finset.card_le_univ]
    simp only [
      <-Nat.card_eq_fintype_card,
      Std.le_refl,
      true_and]
    -- change the goal to (not) coprimality using optimal_iff_coprime_mul
    rw [ne_eq, pow_optimal_iff_coprime_mul 3]
    -- expand order of multiplicative cycle
    obtain ⟨n, n_word_sized⟩ := w_word_sized.out
    conv => arg 1 ; rhs ; calc Nat.card (WordField w)ˣ
      _ = Nat.card (WordField w) - 1 := by apply Nat.card_units
      _ = 2^w - 1                    := by rw [WordField.card]
      _ = 2^2^n - 1                  := by rw [n_word_sized]
    -- note n != 0, otherwise that would imply w = 1
    --
    -- note we do need w > 1, otherwise 1^3=1 and 0^3=0
    have n_nezero : n ≠ 0
      := by
        by_contra n_eqzero
        absurd n_word_sized
        simp only [n_eqzero, pow_zero]
        exact ne_of_gt w_gt_one.out
    -- 3 divides products of Fermat numbers
    have three_dvd_fermat_prod : Dvd.dvd 3 (2^2^n - 1)
      := by
        -- first let's prove 2^2^n - 1 _is_ a product of Fermat
        -- numbers
        have fermat_prod
          : 2^2^n - 1 = ∏ k ∈ Finset.range n, k.fermatNumber
          := by
            calc 2^2^n - 1
              _ = (2^2^n + 1) - 2       := by norm_num
              _ = n.fermatNumber - 2    := by rw [<-Nat.fermatNumber]
            exact (Nat.prod_fermatNumber n).symm
        rw [fermat_prod]
        -- conveniently, 3 is the smallest Fermat number
        rw [<-Nat.fermatNumber_zero]
        -- which means 3 divides all non-trivial Fermat products
        refine Finset.dvd_prod_of_mem Nat.fermatNumber ?_
        -- just have to show e > 0
        rw [Finset.mem_range, <-Nat.ne_zero_iff_zero_lt]
        exact n_nezero
    -- which means 3 is not coprime with 2^2^n-1
    exact (Nat.Prime.dvd_iff_not_coprime Nat.prime_three).mp
      three_dvd_fermat_prod


