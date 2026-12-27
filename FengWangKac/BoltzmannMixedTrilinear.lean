import FengWangKac.BoltzmannArcIntegration

/-! # A cutoff-independent estimate on mixed derivatives of the collision operator -/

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

namespace PowerAngles

theorem transport_mixed (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hγ : VerySoft γ) (hc : Cubic h m L) (hi : I.length ≤ 2)
    (hP : FactorBounds P a Λ) (hB : FirstBound B (9*L)) (v : Velocity) :
    |transportPart (regularAngles b ν θ ε) γ P (partialD I h) B v| ≤
      mixedCost b ν θ c C m Λ L δ * veilCost a γ +
        δ * cubicDissipation (regularAngles b ν θ ε) γ a m h v := by
  haveI := hb.finite hε.1
  have hr := regularAngles_le hb.exponent.1 hε.1 b θ
  obtain ⟨hi',he⟩ := transport_mixed_eq hb.folded hr hγ hP (hc.first_bound hi) hB.toSupBound v
  have hs := (spinMajor_expected hγ hP.temperature v).scale
    (mixedCost_nonneg hb hc.floor_pos hP.pos.le L hδ)
  have hd := hc.dissipation_integrable (ρ := regularAngles b ν θ ε) hγ hP.temperature v
  have hk : Integrable (fun x => ∫ s, arcDissipation a m h v x s ∂regularAngles b ν θ ε)
      (spinLaw γ) := hd.integral_prod_left
  rw [he,cubicDissipation]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono hi'.abs (hs.integrable.add (hk.const_mul δ))
    (fun x => hb.mixed_arc hε hδ hc hi hP hB v x)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hs.integrable (hk.const_mul δ),integral_const_mul δ,integral_prod (fun z => arcDissipation a m h v z.1 z.2) hd]
  exact add_le_add hs.le le_rfl

end PowerAngles

def derivativeCost (b : Angular) (ν θ c C γ a m Λ L δ : ℝ) :=
  lowCost a γ Λ (9*L)*b.betaTwo + mixedCost b ν θ c C m Λ L δ * veilCost a γ

theorem derivativeCost_nonneg (hb : PowerAngles b β ν θ c C) (hm : 0 < m) (hΛ : 0 ≤ Λ)
    (γ a L : ℝ) (hδ : 0 < δ) :
    0 ≤ derivativeCost b ν θ c C γ a m Λ L δ :=
  add_nonneg (mul_nonneg (lowCost_nonneg _ _ hΛ _) b.second_pos.le)
    (mul_nonneg (mixedCost_nonneg hb hm hΛ _ hδ) (veilCost_nonneg _ _))

theorem PowerAngles.trilinear_mixed (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hγ : VerySoft γ) (hc : Cubic h m L) (hi : I.length ≤ 2)
    (hP : FactorBounds P a Λ) (hB : FirstBound B (9*L)) (v : Velocity) :
    |trilinear (regularAngles b ν θ ε) γ P (partialD I h) B v| ≤
      derivativeCost b ν θ c C γ a m Λ L δ +
        δ * cubicDissipation (regularAngles b ν θ ε) γ a m h v := by
  haveI := hb.finite hε.1
  have hr := regularAngles_le hb.exponent.1 hε.1 b θ
  have hA := hc.first_bound hi
  rw [trilinear_split hγ hP hA.toSupBound hB.toSupBound,derivativeCost,add_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    (trilinear_low hb.folded hr hγ hP (constant_test (hA.bound v)) hB.toSupBound v)
    (hb.transport_mixed hε hδ hγ hc hi hP hB v))

end FengWangKac.Boltzmann
