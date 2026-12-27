import FengWangKac.BoltzmannLocalStep

/-! # Detailed balance of the uniformized step on product densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g h ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

theorem step_symmetric (hw : Clock W L) (hi : Integrable P)
    (hi' : Integrable (step W L P)) (hm : Measurable P) (hp : ∀ p, ‖P p‖ ≤ C)
    (hj : Measurable J) (hu : ∀ p, ‖J p‖ ≤ B) :
    (∫ p, J p * step W L P p) = ∫ p, P p * step W L J p := by
  have h := hw.bounded.symmetric hi hj.aestronglyMeasurable hu
  have hk : Integrable (fun p => P p * step W L J p) := by
    simpa only [mul_comm] using hi.bdd_mul
      (step_meas W L hj).aestronglyMeasurable ⟨B, hw.step_bound hu⟩
  have h₀ := hi.bdd_mul hj.aestronglyMeasurable ⟨B,hu⟩
  have h₁ := hi'.bdd_mul hj.aestronglyMeasurable ⟨B,hu⟩
  simp_rw [hw.step_formula hm hp, hw.step_formula hj hu,
    show ∀ x y z : ℝ, x*(L*(y-z)) = L*(x*y-x*z) from fun _ _ _ => by ring,
    show ∀ p, P p*J p = J p*P p from fun _ => mul_comm _ _] at h
  rw [integral_const_mul, integral_const_mul, integral_sub h₁ h₀, integral_sub hk h₀] at h
  exact sub_left_injective (mul_left_cancel₀ hw.positive.ne' h)

theorem step_nonneg (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a) (p : Pair) :
    0 ≤ step W L (product f g) p :=
  positive_step hw (fun q => mul_nonneg (hf.nonneg q.1) (hg.nonneg q.2)) p

theorem step_int (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a) :
    Integrable (step W L (product f g)) := by
  refine ((pairBell_integrable hf.decay).const_mul (C*B)).mono'
    (step_meas W L (hf.product_meas hg)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  exact (Real.norm_of_nonneg (step_nonneg hw hf hg p)).trans_le (ceiling_step hw hf hg p)

theorem product_step_symmetric (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a)
    (hj : Measurable J) (hu : ∀ p, ‖J p‖ ≤ M) :
    (∫ p, J p * step W L (product f g) p) = ∫ p, product f g p * step W L J p :=
  step_symmetric hw (hf.int.mul_prod hg.int) (step_int hw hf hg) (hf.product_meas hg)
    (hf.product_bound hg) hj hu

end Uniformization.Local

end FengWangKac.Boltzmann
