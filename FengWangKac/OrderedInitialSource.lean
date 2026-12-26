import FengWangKac.OrderedInitialData

/-! # Growth of the sources in the differentiated equations -/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered

variable {k j : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c t : ℝ}

def force {j : ℕ} (f : Velocity → ℝ) (S : Velocity → DiffusionFrame)
    (I : Index j) (v : Velocity) : ℝ :=
  8*π*(f v * orderedD I f v) + remainder (entries S) f (List.ofFn I) v

def cost (k : ℕ) (K : ℝ) := (2^(k+1)+1) * (9*K*(K+1) + 8*π*(K*K))

theorem cost_pos (k : ℕ) (hK : 0 < K) : 0 < cost k K := by unfold cost; positivity

namespace Data
variable (d : Data k u σ K c)
include d

theorem equation (hj : j ≤ k+1) (I : Index j) (ht : 0 < t) (v : Velocity) :
    scoreOperator (σ t v) 0 (component u I) t v = force (u t) (σ t) I v := by
  have hr : Regular j (entries (σ t)) :=
    fun n hn => d.regular t ht n (by omega)
  have he := d.classical.ordered_commutator d.smooth ht hr I v
  simp only [scoreOperator,component,force,higherOperator,
    show ∀ p, frameBilinear (σ t v) 0 p = 0 by simp [frameBilinear],mul_zero,sub_zero] at he ⊢
  linarith only [he]

theorem force_bound (hj : j ≤ k+1) (I : Index j) (ht : 0 < t) (v : Velocity)
    {X : ℝ} (hx : 0 ≤ X)
    (hb : ∀ J : Word, J.length ≤ j+1 → |partialD J (u t) v| ≤ K + X) :
    |force (u t) (σ t) I v| ≤ cost k K * (X+1) := by
  have hK := d.Kpos
  let B := 9*K*(K+1) + 8*π*(K*K)
  have hB : 0 < B := by unfold B; positivity
  have hr (J L : Word) (hJ : J.length ≤ k+1) (hL : L.length ≤ k+1) :
      |8*π*(partialD J (u t) v * partialD L (u t) v)| ≤ 8*π*(K*K) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8*π), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (d.prior t ht.le J hJ v) (d.prior t ht.le L hL v)
        (abs_nonneg _) hK.le) (by positivity)
  have he (p : Split) (hp : p ∈ splits (List.ofFn I)) :
      |term (entries (σ t)) (u t) p v| ≤ B * (X+1) := by
    obtain ⟨h₁,h₂⟩ := split_lengths hp
    rw [List.length_ofFn] at h₂
    refine (abs_add_le _ _).trans ((add_le_add (frozen_bound
      (d.coefficient t ht _ h₁ (by omega) · · v)
      (fun i l => hb (i::l::p.2) (by simp; omega)))
      (hr _ _ (by omega) (by omega))).trans ?_)
    unfold B
    linarith only [mul_nonneg (sq_nonneg K) hx,show 0 ≤ 8*π*(K*K)*X by positivity,
      show 0 ≤ 9*K by positivity]
  have hl (l : List Split) (hl : ∀ p ∈ l, p ∈ splits (List.ofFn I)) :
      |collect (entries (σ t)) (u t) l v| ≤ l.length * (B * (X+1)) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      refine (abs_add_le _ _).trans ((add_le_add (he p (hl _ (by simp)))
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))).trans_eq ?_)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  have hr' : |8*π*(u t v * orderedD I (u t) v)| ≤ B * (X+1) :=
    (hr [] (List.ofFn I) (by simp) (by simpa using hj)).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ 9*K*(K+1))).trans
        (le_mul_of_one_le_right hB.le (by linarith only [hx])))
  have hn : ((splits (List.ofFn I)).length : ℝ) ≤ 2^(k+1) := by
    have hs := splits_length (List.ofFn I)
    rw [List.length_ofFn] at hs
    exact_mod_cast (show (splits (List.ofFn I)).length ≤ 2^(k+1) from
      (Nat.le_succ _).trans (hs.le.trans (Nat.pow_le_pow_right (by decide) hj)))
  refine (abs_add_le _ _).trans ((add_le_add hr'
    ((hl _ (fun _ hp => hp)).trans (mul_le_mul_of_nonneg_right hn (by positivity)))).trans_eq ?_)
  unfold cost B
  ring

theorem force_lower (I : Index k) (ht : 0 < t) (v : Velocity) :
    |force (u t) (σ t) I v| ≤ cost k K := by
  simpa using d.force_bound (Nat.le_succ _) I ht v (le_refl (0:ℝ))
    (fun J hJ => (d.prior t ht.le J hJ v).trans (le_add_of_nonneg_right le_rfl))

theorem force_upper (I : Index (k+1)) (ht : 0 < t) (v : Velocity) :
    |force (u t) (σ t) I v| ≤ cost k K * (√(orderedSquare (k+2) (u t) v)+1) := by
  apply d.force_bound le_rfl I ht v (sqrt_nonneg _)
  intro J hJ
  rcases hJ.eq_or_lt with hJ|hJ
  · exact (word_le hJ _ _).trans (le_add_of_nonneg_left d.Kpos.le)
  exact (d.prior t ht.le J (Nat.le_of_lt_succ hJ) v).trans
    (le_add_of_nonneg_right (sqrt_nonneg _))

end Data
end FengWangKac.OrderedInitial
