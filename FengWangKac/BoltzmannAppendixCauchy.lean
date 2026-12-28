import FengWangKac.BoltzmannAppendixTimeSeries

/-! # Absolute summability of the double collision series -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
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

variable {A₀ : ℕ → ℝ}

theorem flux_tsum (hs : ∀ v, Summable fun i => seq i v)
    (P : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :
    (∑' ij : ℕ × ℕ, spinFlux P (seq ij.1) (seq ij.2) v s x) =
      spinFlux P (fun y => ∑' i, seq i y) (fun y => ∑' i, seq i y) v s x := by
  have hi (y z : Velocity) := summable_mul_of_summable_norm
    (((hs y).mul_left (P (partner v x))).norm) (hs z).norm
  unfold spinFlux spinGain spinLoss
  rw [(hi (v + kick s x) (partner v x - kick s x)).tsum_sub (hi v (partner v x)),
    ← ((hs _).mul_left _).tsum_mul_tsum (hs _) (hi _ _),
    ← ((hs _).mul_left _).tsum_mul_tsum (hs _) (hi _ _),
    (hs _).tsum_mul_left,(hs _).tsum_mul_left]

theorem antidiagonal_tsum {G : ℕ × ℕ → ℝ} (hs : Summable G) :
    (∑' ij, G ij) = ∑' n, ∑ ij ∈ Finset.antidiagonal n, G ij := by
  rw [← Finset.sigmaAntidiagonalEquivProd.tsum_eq G]
  refine (Finset.sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma.trans ?_
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  conv_rhs => rw [← Finset.sum_finset_coe]
  rfl

variable [IsFiniteMeasure ρ]

theorem collision_tsum (hγ : VerySoft γ) (hp : FactorBounds P a Λ)
    (hs : Summable A₀) (hf : ∀ i, Cap (seq i) (A₀ i) R) (v : Velocity) :
    trilinear ρ γ P (fun y => ∑' i, seq i y) (fun y => ∑' i, seq i y) v =
      ∑' n, ∑ ij ∈ Finset.antidiagonal n, trilinear ρ γ P (seq ij.1) (seq ij.2) v := by
  let μ := (spinLaw γ).prod ρ
  let F := fun (ij : ℕ × ℕ) (z : Spin × ℝ) => spinFlux P (seq ij.1) (seq ij.2) v z.2 z.1
  have h₀ : 0 ≤ A₀ := fun i => (hf i).nonneg
  have hi (ij) : Integrable (F ij) μ :=
    flux_integrable hγ hp (commonSup (hf ij.1).sup (le_max_left _ (A₀ ij.2)))
      (commonSup (hf ij.2).sup (le_max_right _ _)) v
  have hf' : Summable fun ij => ∫ z, ‖F ij z‖ ∂μ := by
    have hm := spinMajor_expected_prod hγ hp.temperature v ρ
    refine .of_nonneg_of_le (fun ij => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((hs.mul_of_nonneg hs h₀ h₀).mul_left (fluxPrice ρ γ a Λ * shield R v))
    intro ij
    have hh := hp.pos
    have h₁ := (hf ij.1).nonneg
    have h₂ := (hf ij.2).nonneg
    have h₃ := shield_nonneg (hf 0).radius v
    have hb := hm.scale (show 0 ≤ 32 * Λ * A₀ ij.1 * A₀ ij.2 * shield R v by positivity)
    refine (integral_mono (hi ij).norm hb.integrable (fun z => (Real.norm_eq_abs _).trans_le
      (cap_flux hp (hf ij.1) (hf ij.2) v z.2 z.1))).trans (hb.le.trans_eq ?_)
    unfold fluxPrice
    ring
  have he := hasSum_integral_of_summable_integral_norm hi hf'
  refine Eq.trans ?_ (antidiagonal_tsum he.summable)
  refine Eq.trans ?_ he.tsum_eq.symm
  exact integral_congr_ae (ae_of_all _ fun z =>
    (flux_tsum (cap_summable hs hf) P v z.2 z.1).symm)

end Regularized
end Appendix

end FengWangKac.Boltzmann
