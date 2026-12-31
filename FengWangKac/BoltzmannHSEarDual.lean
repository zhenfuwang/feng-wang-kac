import FengWangKac.BoltzmannHSEaqDrift
import FengWangKac.BoltzmannHSUtStrong
import FengWangKac.BoltzmannIntegralAE

/-! # Time differentiation of a compactly supported mass probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem Probe.int_of_integrable (hp : Probe r ψ) (hi : Integrable f) (x : Velocity) :
    Integrable (fun v => ψ (v-x)*f v) := by
  exact hi.bdd_mul (hp.cont.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable
    ⟨1,fun v => (Real.norm_eq_abs _).trans_le (hp.bound _)⟩

def sampleLinear (hp : Probe r ψ) (x : Velocity) : Space →ₗ[ℝ] ℝ where
  toFun H := sample ψ H x
  map_add' H J := by
    unfold sample
    rw [← integral_add (hp.int_of_integrable (L1.integrable_coeFn H) x)
      (hp.int_of_integrable (L1.integrable_coeFn J) x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add H J] with v hv
    rw [hv,Pi.add_apply,mul_add]
  map_smul' c H := by
    unfold sample
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c H] with v hv
    rw [hv,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def sampleDual (hp : Probe r ψ) (x : Velocity) : Space →L[ℝ] ℝ :=
  (sampleLinear hp x).mkContinuous 1 fun H => by
    change ‖∫ v, ψ (v-x)*H v‖ ≤ 1 * ‖H‖
    rw [one_mul,L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (hp.int_of_integrable (L1.integrable_coeFn H) x).norm
      (L1.integrable_coeFn H).norm fun v => ?_)
    simp only [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (hp.bound _))

theorem sampleDual_eq (hp : Probe r ψ) (x : Velocity) (hi : Integrable f) :
    sampleDual hp x (embed f) = sample ψ f x := by
  change sample ψ (embed f) x = _
  unfold sample
  refine integral_congr_ae ?_
  filter_upwards [ae_embed hi] with v hv
  rw [hv]

theorem sample_deriv (hl : S.Limit φ u) (ht : 0 < t) (hp : Probe r ψ) (x : Velocity) :
    HasDerivAt (fun a => sample ψ (u a) x) (sample ψ (flux b γ (u t)) x) t := by
  have he := ((sampleDual hp x).hasFDerivAt (x := embed (u t))).comp_hasDerivWithinAt t
    (StrongLimit.derivative hl ht.le)
  rw [sampleDual_eq hp x (Viscosity.flux_integrable (hl.difference_integrable ht.le))] at he
  have hh := he.congr (f₁ := fun a => sample ψ (u a) x)
    (fun a ha => (sampleDual_eq hp x (hl.density a ha).integrable).symm)
    (sampleDual_eq hp x (hl.density t ht.le).integrable).symm
  exact hh.hasDerivAt (Ici_mem_nhds ht)

theorem tapered_deriv (hl : S.Limit φ u) (ht : 0 < t) (hp : Probe r ψ) (X : ℝ)
    (x : Velocity) :
    HasDerivAt (fun a => tapered X ψ (u a) x) (variation b γ X ψ (u t) x) t :=
  (sample_deriv hl ht hp x).const_mul _

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
