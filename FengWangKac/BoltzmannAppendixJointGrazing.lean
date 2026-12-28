import FengWangKac.BoltzmannAppendixFormReserve

/-! # Joint integrability and final reduction to a one-dimensional paired inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem DominatedForm.joint {P' : ℝ → Spin → ℝ}
    (h : DominatedForm v P') (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (hp : ContinuousOn (Function.uncurry P') regularSites) :
    Integrable (Function.uncurry P') ((angleMeasure b).prod (spinLaw γ)) := by
  letI := hc.angleFinite
  obtain ⟨B,hB⟩ := h
  have hm := hp.aestronglyMeasurable (μ := (angleMeasure b).prod (spinLaw γ)) regularSites_meas
  rw [Measure.restrict_eq_self_of_ae_mem (sites_full hb γ)] at hm
  refine (((reserve_int hγ v).comp_snd (angleMeasure b)).const_mul B).mono' hm ?_
  filter_upwards [sites_full hb γ] with z hz
  exact (Real.norm_eq_abs _).trans_le (hB _ hz.1 _ hz.2)

def pairedControl (γ M ζ B : ℝ) (v : Velocity) (P : ℝ → Spin → ℝ) : Prop :=
  ∀ τ : Spin → Spin, Reflection γ τ → ∀ x : Spin, 0 < x.1 →
    Absorption (aperture ζ v) (M * aperture ζ v) (B * envelope v x)
      (fun θ => P θ x + P θ (τ x))

theorem slope_reduction (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hz : ζ ∈ Ioc (0:ℝ) 1) (hf : Datum f C' s L)
    (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) (hB : 0 ≤ B)
    (hp : pairedControl γ (multiplierPrice ν₀ l D') ζ B v (shiftedTest f γ K v ξ)) :
    slopeTest f (Q (full (tilted b (π/2) hb.exponent.1 he) γ) f f) v ξ K ≤
      (B * grazingPrice b γ ν₀ l D' + farSlopeCost c C s A ζ * allowanceCost b γ) *
        bracket v^2 := by
  have hi := (shifted_dominated_form hf hγ K v ha.unit).joint
    (tilt_folded hb.folded _ he _) (hb.tilted_cutoff he) hγ (shifted_continuous hw _ _ _ _)
  obtain ⟨τ,ht⟩ := reflection γ
  rw [add_mul]
  exact (shifted_grazing hb hγ he hz.1 hf hw ha).trans (add_le_add
    (small_angles hb hγ he ((aperture_le hz.1.le v).trans hz.2) ht hB v hi (hp τ ht)) le_rfl)

theorem bend_reduction (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hz : ζ ∈ Ioc (0:ℝ) 1) (hf : Datum f C' s L)
    (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η) (hB : 0 ≤ B)
    (hp : pairedControl γ (multiplierPrice ν₀ l D') ζ B v (secondForm f γ K v ξ η)) :
    bendTest f (Q (full (tilted b (π/2) hb.exponent.1 he) γ) f f) v ξ η K ≤
      (B * grazingPrice b γ ν₀ l D' + farBendCost c C s A ζ * allowanceCost b γ) *
        bracket v^2 := by
  have hi := (second_dominated_form hf hγ K v ha.left ha.right).joint
    (tilt_folded hb.folded _ he _) (hb.tilted_cutoff he) hγ (second_continuous hw _ _ _ _ _)
  obtain ⟨τ,ht⟩ := reflection γ
  rw [add_mul]
  exact (bend_grazing hb hγ he hz.1 hf hw ha).trans (add_le_add
    (small_angles hb hγ he ((aperture_le hz.1.le v).trans hz.2) ht hB v hi (hp τ ht)) le_rfl)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
