import FengWangKac.BoltzmannEntropyCompactGain
import FengWangKac.BoltzmannContinuationBand

/-! # Large finite angular masses below a power singularity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem cut_band (hb : GoodCut b δ) :
    (angleMeasure b).real (Continuation.band δ) ≤ (angleCut b δ).mass := by
  let A := Continuation.band δ
  have hm : MeasurableSet A := measurableSet_Ioc
  have he : angleMeasure b A = angleMeasure (angleCut b δ) A := by
    have hm' : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hm
    rw [← lintegral_indicator_one hm,← lintegral_indicator_one hm,
      angleMeasure_lintegral b hm',
      angleMeasure_lintegral (angleCut b δ) hm']
    refine lintegral_congr (fun σ => ?_)
    by_cases h : arccos (dot pole σ) ∈ A
    · have hx := abs_le.mp (abs_dot pole σ)
      have hu := Real.cos_le_cos_of_nonneg_of_le_pi hb.range.1.le
        (Real.arccos_le_pi _) (show δ ≤ arccos (dot pole σ) from h.1.le)
      rw [Real.cos_arccos hx.1 hx.2] at hu
      rw [angleCut_eq hb.positive,truncatedAngle,if_pos hu]
    rw [indicator_of_notMem h,mul_zero,mul_zero]
  haveI := hb.cutoff.angleFinite
  rw [Measure.real,he]
  exact (measureReal_mono (μ := angleMeasure (angleCut b δ)) (subset_univ A)).trans_eq
    (by rw [Measure.real,angleMeasure_mass hb.cutoff,ENNReal.toReal_ofReal hb.cutoff.mass_pos.le])

theorem cut_mass (hb : PowerAngles b β ν₀ (π/2) l D) (K : ℝ) :
    ∃ b' : Angular, b'.Cutoff ∧ b'.Folded ∧ (∀ c, b' c ≤ b c) ∧ K ≤ b'.mass := by
  have hl := hb.lower_pos
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((eventually_good_cut hb.folded).and
    ((show ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioc (0:ℝ) (π/4) from
      Ioc_mem_nhdsGT (by positivity)).and (small_cost hb.exponent.1
        (by positivity : 0 < l*2^(-1-ν₀)) K))).exists
  refine ⟨_,hδ.cutoff,angleCut_folded hb.folded δ,angleCut_le _ _,?_⟩
  have hd := hδ.range.1
  have hh := (Continuation.band_measure hb hd (by linarith [h₁.2])).2
  refine le_trans ?_ (hh.trans (cut_band hδ))
  rw [Real.mul_rpow (by norm_num) hd.le,show -1-ν₀ = (-1)+(-ν₀) by ring,
    Real.rpow_add hd,Real.rpow_neg_one,Real.rpow_neg hd.le]
  convert (le_div_iff₀ (Real.rpow_pos_of_pos hd ν₀)).mpr h₂ using 1
  field_simp
  rw [sub_eq_add_neg]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
