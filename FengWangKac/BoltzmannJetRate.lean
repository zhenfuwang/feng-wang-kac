import FengWangKac.BoltzmannJetMotion

/-! # Absorb mixed derivatives in the evolution of the full cubic energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def jetRate (h g : Velocity → ℝ) (v : Velocity) :=
  ∑ I ∈ wordsThrough 3, 2 * partialD I h v * partialD I g v

def jetMultiplier (L : ℝ) := (wordsThrough 3).card * (2*L*27)

def absorption (L : ℝ) := 1/(2*(1+jetMultiplier L))

def jetCost (b : Angular) (ν θ c C γ a m Λ L : ℝ) :=
  jetMultiplier L * derivativeCost b ν θ c C γ a m Λ L (absorption L)

theorem jetMultiplier_nonneg (hl : 0 ≤ L) : 0 ≤ jetMultiplier L := by
  unfold jetMultiplier
  positivity

theorem absorption_pos (hl : 0 ≤ L) : 0 < absorption L := by
  have := jetMultiplier_nonneg hl
  unfold absorption
  positivity

theorem absorption_le (hl : 0 ≤ L) : jetMultiplier L * absorption L ≤ 1/2 := by
  have := jetMultiplier_nonneg hl
  rw [absorption,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem jetCost_nonneg (hb : PowerAngles b β ν θ c C) (γ a : ℝ)
    (hm : 0 < m) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) :
    0 ≤ jetCost b ν θ c C γ a m Λ L :=
  mul_nonneg (jetMultiplier_nonneg hL)
    (derivativeCost_nonneg hb hm hΛ _ _ _ (absorption_pos hL))

theorem Cubic.rate_error (hc : Cubic h m L) (v : Velocity)
    (he : ∀ I : Word, I.length ≤ 3 →
      |partialD I g v - principalMotion ρ γ a h I v| ≤ 27 * C) :
    jetRate h g v - principalRate ρ γ a h v ≤ jetMultiplier L * C := by
  rw [jetRate,principalRate,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun _ => 2*L*27*C) ?_).trans_eq ?_
  · intro I hi
    have hI := mem_wordsThrough.mp hi
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hc.bound I hI v) zero_le_two)
      (he I hI) (abs_nonneg _) (mul_nonneg zero_le_two hc.pos.le)).trans_eq ?_
    ring
  rw [Finset.sum_const,nsmul_eq_mul,jetMultiplier]
  ring

theorem PowerAngles.jet_estimate (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (he : ∀ w, jetEnergy h w ≤ R) (v : Velocity) :
    jetRate h (regularCollision (regularAngles b ν θ ε) γ a h) v +
      cubicDissipation (regularAngles b ν θ ε) γ a m h v / 2 ≤
      jetFrequency (regularAngles b ν θ ε) γ a Λ L * (R-jetEnergy h v) +
        jetCost b ν θ c C γ a m Λ L := by
  haveI := hb.finite hε.1
  have hp := hc.principal_ineq (regularAngles b ν θ ε) hγ hM he v
  have hr := hc.rate_error (g := regularCollision (regularAngles b ν θ ε) γ a h) v
    (fun _ hi => hb.derivative_estimate hε (absorption_pos hc.pos.le) hγ hM hc hi v)
  have ht := mul_le_mul_of_nonneg_right (absorption_le hc.pos.le)
    (cubicDissipation_nonneg hc.floor_pos hM.base.temperature h v (regularAngles b ν θ ε) γ)
  unfold jetCost
  linarith only [hp,hr,ht]

end FengWangKac.Boltzmann
