import FengWangKac.OrderedTrace
import FengWangKac.InitialSecond

/-!
# The differentiated equation near the initial time

Fix k and write the equation for the ordered derivatives of length k
and k+1. All derivatives through k+1 are bounded by induction. The
highest order k+2 is required only on the initial slice.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered

abbrev Index (k : ℕ) := Fin k → Fin 3

def component {k : ℕ} (u : ℝ → Velocity → ℝ) (I : Index k) (t : ℝ) :=
  orderedD I (u t)

structure Data (k : ℕ) (u : ℝ → Velocity → ℝ) (σ : ℝ → Velocity → DiffusionFrame)
    (K c : ℝ) : Prop where
  classical : IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  jets : Jets (k+2) (u 0)
  Kpos : 0 < K
  cpos : 0 < c
  lower : ∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖^2 ≤ frameQuadratic (σ t v) p
  upper : ∀ t, 0 < t → ∀ v p, frameQuadratic (σ t v) p ≤ K / bracket v * ‖p‖^2
  initial : ∀ I : Word, I.length ≤ k+2 → ∀ v, |partialD I (u 0) v| ≤ K
  prior : ∀ t, 0 ≤ t → ∀ I : Word, I.length ≤ k+1 → ∀ v, |partialD I (u t) v| ≤ K
  regular : ∀ t, 0 < t → Regular (k+2) (entries (σ t))
  coefficient : ∀ t, 0 < t → ∀ I : Word, 0 < I.length → I.length ≤ k+2 → ∀ i j v,
    |jet (entries (σ t)) I i j v| ≤ K

variable {k j : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c A B l L : ℝ}

private theorem absorb {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ B > (0 : ℝ), ∀ v, bracket v ^ k * exp (-α * ‖v‖ ^ 2) ≤
      B * exp (-(α / 2) * ‖v‖ ^ 2) := by
  let r : ℝ := ((k : ℝ) + 1) / (α / 2)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r ^ k * exp (α / 2), by positivity, ?_⟩
  intro v
  have h₁ : bracket v ≤ bracket v ^ 2 := by nlinarith [bracket_ge_one v]
  have hb : bracket v ≤ r * exp (bracket v ^ 2 / r) :=
    h₁.trans ((div_le_iff₀' hr).mp (by linarith only [add_one_le_exp (bracket v ^ 2 / r)]))
  have hbk : bracket v ^ k ≤ r ^ k * exp (α / 2 * bracket v ^ 2) := by
    refine (pow_le_pow_left₀ (bracket_pos v).le hb k).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le _)
    rw [← mul_div_assoc, div_le_iff₀ hr]
    unfold r
    rw [mul_comm (α / 2), mul_assoc, mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (bracket v)]
  refine (mul_le_mul_of_nonneg_right hbk (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, bracket_sq]
  congr 2
  ring

theorem data (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hl : 0 < l) (hL : 0 < L) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hj : Jets (k+2) (u 0)) (hi : DensityBounds (k+2) A (u 0))
    (hb : ∀ t, 0 ≤ t → DensityBounds (k+1) B (u t)) :
    ∃ K c, Data k u σ K c := by
  obtain ⟨M,hM,hm⟩ := absorb hl (k+2)
  obtain ⟨C,hC,c,hc,ha⟩ := InitialSecond.coefficients hl hL
  obtain ⟨P,hP,hp⟩ := landau_higher_entries (k+2) (mul_pos hB hL) hl
  let K := (A+B)*L*M + C + P
  have hC' : C ≤ K := by unfold K; linarith only [hP,show 0 < (A+B)*L*M by positivity]
  have hp' : P ≤ K := le_add_of_nonneg_left (by positivity)
  have hf (t) (ht : 0 ≤ t) : Continuous (u t) :=
    h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)
  have hh (t) (ht : 0 < t) := hp (HigherDiffusion.Data.of_relative hL hl hB
    (smooth_space hs ht) (fun v => ((hg t ht.le).pointwise_bounds (hf t ht.le) v).2)
    (fun j hj => (hb t ht.le).tuple j (Nat.le_of_lt_succ hj))) (h.factor t ht)
  have bound {t D : ℝ} (ht : 0 ≤ t) (hd : D ≤ A+B) (I : Word)
      (hI : I.length ≤ k+2) (v : Velocity) : D * bracket v ^ I.length * u t v ≤ K := by
    have hv := bracket_pos v
    have hv' : bracket v ^ (k+2) * exp (-l * ‖v‖^2) ≤ M :=
      (hm v).trans (mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hl]) (sq_nonneg _))))
    calc
      _ ≤ (A+B) * bracket v ^ (k+2) * (L * exp (-l * ‖v‖^2)) :=
        mul_le_mul (mul_le_mul hd (pow_le_pow_right₀ (bracket_ge_one _) hI)
          (by positivity) (by positivity)) ((hg t ht).pointwise_bounds (hf t ht) v).2
          (h.nonneg t ht v) (by positivity)
      _ = (A+B)*L*(bracket v ^ (k+2) * exp (-l * ‖v‖^2)) := by ring
      _ ≤ (A+B)*L*M := mul_le_mul_of_nonneg_left hv' (by positivity)
      _ ≤ K := by unfold K; linarith
  refine ⟨K,c,h,hs,hj,hC.trans_le hC',hc,?_,?_,?_,?_,fun t ht => (hh t ht).1,?_⟩
  · intro t ht v p
    rw [h.factor t ht]
    exact (ha _ (hf t ht.le) (hg t ht.le)).1.lower v p
  · intro t ht v p
    rw [h.factor t ht]
    exact ((ha _ (hf t ht.le) (hg t ht.le)).2 v p).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC' (bracket_pos _).le)
        (sq_nonneg _))
  · intro I hI v
    exact (hi I hI v).trans (bound le_rfl (le_add_of_nonneg_right hB.le) I hI v)
  · intro t ht I hI v
    exact (hb t ht I hI v).trans (bound ht (le_add_of_nonneg_left hA.le) I (by omega) v)
  · intro t ht I hI hI' i j v
    rw [jet,← orderedD_get]
    exact ((hh t ht).2 _ hI hI' _ i j v).trans
      ((div_le_self hP.le (one_le_pow₀ (bracket_ge_one _))).trans hp')

namespace Data
variable (d : Data k u σ K c)
include d

theorem frame_upper (t) (ht : 0 < t) (v p : Velocity) :
    frameQuadratic (σ t v) p ≤ K * ‖p‖^2 :=
  (d.upper t ht v p).trans (mul_le_mul_of_nonneg_right
    (div_le_self d.Kpos.le (bracket_ge_one _)) (sq_nonneg _))

theorem component_continuous (I : Index k) :
    ContinuousOn (Function.uncurry (component u I)) (Ici 0 ×ˢ univ) := by
  have hb : BoundedOrder (k+1) u :=
    fun _ => ⟨1,one_pos,K,d.Kpos.le,fun t ht J hj v _ => d.prior _ ht.1 _ hj.le _⟩
  exact hb.continuous d.classical.continuous d.smooth (d.jets.mono (Nat.le_succ _))
    (List.ofFn I) (by simp)

theorem component_smooth (I : Index j) :
    ContDiffOn ℝ ∞ (Function.uncurry (component u I)) (Ioi 0 ×ˢ univ) :=
  smooth_orderedDerivative d.smooth ((List.ofFn I).map basis)

theorem component_time (I : Index j) {t : ℝ} (ht : 0 < t) (v : Velocity) :
    DifferentiableAt ℝ (fun s => component u I s v) t :=
  ordered_time_diff d.smooth ht ((List.ofFn I).map basis) v

end Data
end FengWangKac.OrderedInitial
