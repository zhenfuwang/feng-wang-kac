import FengWangKac.BoltzmannStaticProductLaw
import FengWangKac.BoltzmannStaticResponse

/-! # Uniform fluctuations of empirical averages including laws with vacuum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal

theorem variance (hf : Density f) (hξ : Comparison.UnitTest ξ) (n : ℕ) :
    Expected (ParticleFisher.law (tensorDensity (N := n) f))
      (fun V => (sampleSum ξ V - n * read f ξ)^2) n := by
  haveI := law_prob hf
  have hμ := read_range hf hξ
  have hi : MemLp ξ 2 (velocityLaw f) :=
    MemLp.of_bound hξ.meas.aestronglyMeasurable 1 (ae_of_all _ hξ.abs_le)
  have hj : MemLp (fun v => ξ v - read f ξ) 2 (velocityLaw f) := hi.sub (memLp_const _)
  have hz : (∫ v, ξ v - read f ξ ∂velocityLaw f) = 0 := by
    rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul,law_read hf,sub_self]
  have he : (∫ v, (ξ v - read f ξ)^2 ∂velocityLaw f) ≤ 1 := by
    refine (integral_mono (memLp_two_iff_integrable_sq hj.1 |>.mp hj)
      (integrable_const (1:ℝ)) fun v => ?_).trans_eq (by simp)
    rw [← sq_abs]
    have hh := hξ.range v
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hμ.2,hh.1],by linarith [hμ.1,hh.2]⟩ : |ξ v - read f ξ| ≤ 1) 2).trans_eq
        (one_pow _)
  obtain ⟨hu,hb⟩ := Sums.single_variance hj hz he n
  rw [product_law hf]
  simpa only [Sums.single,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sampleSum] using
      (show Expected (Measure.pi (fun _ : Fin n => velocityLaw f))
        (fun V => (Sums.single (fun v => ξ v - read f ξ) V)^2) (n*1) from ⟨hu,hb⟩)

theorem deviation (hf : Density f) (hξ : Comparison.UnitTest ξ) (hn : 0 < (n:ℝ))
    (hε : 0 < ε) :
    Expected (ParticleFisher.law (tensorDensity (N := n) f))
      (fun V => |Boltzmann.sampleMean ξ V - read f ξ|) (ε + (1/ε)/n) := by
  haveI := particle_law_probability (tensorDensity_integrable (N := n) hf.integrable)
    (ae_of_all _ (tensorDensity_nonneg hf.nonneg)) (tensorDensity_mass_one hf.mass)
  have hu := (Expected.const (ParticleFisher.law (tensorDensity (N := n) f)) ε).add
    ((variance hf hξ n).scale (show 0 ≤ (ε * (n:ℝ)^2)⁻¹ by positivity))
  refine (hu.trans (le_of_eq (by field_simp))).mono
    (((measurable_sampleMean hξ.meas).sub measurable_const).abs) (fun _ => abs_nonneg _) ?_
  intro V
  let u := sampleSum ξ V - n * read f ξ
  have he : Boltzmann.sampleMean ξ V - read f ξ = u / n := by
    unfold u
    rw [Boltzmann.sampleMean,sub_div,mul_div_cancel_left₀ _ hn.ne',div_eq_inv_mul]
  rw [he,abs_div,abs_of_pos hn,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity)]
  change ε*n^2 * (|u| / n - ε) ≤ u ^ 2
  field_simp
  nlinarith only [sq_nonneg (|u|-ε*n),sq_abs u,sq_nonneg (ε*n),
    mul_nonneg (abs_nonneg u) (mul_pos hε hn).le]

end Static
end Late
end FengWangKac.Boltzmann
