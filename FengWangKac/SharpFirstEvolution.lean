import FengWangKac.SharpFirstAbsorb
import FengWangKac.SharpFirstInitial
import FengWangKac.SharpTailCommon

/-!
# The first-marginal estimate from the integrated flux

All constants in the estimate are explicit. The norm of the slope
only appears in the instantaneous inequality. The time integral uses
the global power estimate, with the same exponent and score.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {f g : ℝ → Velocity → ℝ}
  {T p M c B : ℝ}

def loss (P : Configuration n → ℝ) (f : Velocity → ℝ)
    (A : Configuration n → Configuration n) (p : ℝ) :=
  ∫ V, powerLossDensity P (tensorDensity f) A p V

theorem loss_nonneg {F : Configuration n → ℝ} {u : Velocity → ℝ}
    (hp : EntropyPair F (tensorDensity u)) (R : Configuration n → Configuration n) (p : ℝ) :
    0 ≤ loss F u R p := by
  apply integral_nonneg_of_ae
  filter_upwards [hp.nonneg,hp.pos] with V hv hu
  exact div_nonneg (mul_nonneg (collisionForm_nonneg _ _)
    (mul_nonneg hu.le (rpow_nonneg (div_nonneg hv hu.le) _))) (by norm_num)

def rateConstant (c B M T : ℝ) :=
  25 * (growth c B * (T + M) * exp (growth c B * T))

theorem rateConstant_nonneg (hc : 0 < c) (hb : 0 ≤ B) (hm : 0 ≤ M) (ht : 0 ≤ T) :
    0 ≤ rateConstant c B M T := by
  have := growth_nonneg hc hb
  unfold rateConstant
  positivity

theorem rate (hn : 1 ≤ n) (hc : 0 < c) (hb : 0 ≤ B) (hm : 0 ≤ M) (ht : 0 ≤ T)
    (hP : ∀ t ∈ Icc 0 T, EntropyPair (P t) (tensorDensity (f t)))
    (hf : ∀ t ∈ Icc 0 T, PositiveDensity (f t))
    (hg : ∀ t ∈ Icc 0 T, g t =ᵐ[volume] oneVelocity hn (P t))
    (h₀ : P 0 =ᵐ[volume] tensorDensity (f 0))
    (hpow : GlobalPowerEstimate P (fun t => tensorDensity (f t)) A T p M)
    {J : ℝ → ℝ} (hi : IntervalIntegrable J volume 0 T)
    (he : ∀ t ∈ Icc 0 T, entropy (g t) (f t) - entropy (g 0) (f 0) ≤ ∫ s in (0:ℝ)..t, J s)
    (hj : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∃ L : ℝ,
      J s ≤ -c * L^2 + B * √(entropy (g s) (f s)) * L +
        B/n * (1 + √(loss (P s) (f s) (A s) p)) * (L + 1/(n:ℝ)^2)) :
    ∀ t ∈ Icc 0 T, firstEntropy hn (P t) (f t) ≤ rateConstant c B M T / (n:ℝ)^2 := by
  let D (s : ℝ) := loss (P s) (f s) (A s) p
  let E (s : ℝ) := entropy (g s) (f s)
  have hh (t) (h : t ∈ Icc 0 T) := compare hn (hP t h) (hf t h) (hg t h)
  have hE (t) (h : t ∈ Icc 0 T) : 0 ≤ E t := (hh t h).2.1
  have hz := initial_entropy hn (hf 0 ⟨le_rfl,ht⟩) h₀ (hg 0 ⟨le_rfl,ht⟩)
  simp only [hz,sub_zero] at he
  have hd : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact loss_nonneg (hP s (Ioc_subset_Icc_self hs)) _ _
  have hu : ∀ᵐ s ∂volume.restrict (Ioc 0 T), J s ≤
      growth c B * E s + growth c B / (n:ℝ)^2 * (1 + D s) := by
    filter_upwards [hj,hd,ae_restrict_mem measurableSet_Ioc] with s hs hds hs'
    obtain ⟨L,hL⟩ := hs
    exact hL.trans (absorb hc hb (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (hE s (Ioc_subset_Icc_self hs')) hds)
  intro t h
  have hr := comparison ht (growth_nonneg hc hb) hm hi hpow.time hd hpow.loss hE he hu t h
  unfold rateConstant
  rw [mul_div_assoc 25]
  exact (hh t h).2.2.2.trans (mul_le_mul_of_nonneg_left hr (by norm_num))

end FengWangKac.Sharp.First
