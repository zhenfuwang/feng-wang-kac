import FengWangKac.BoltzmannHSEbsRemote

/-! # Local Hölder increments and weighted partner translation -/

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


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
def Good (f : Velocity → ℝ) (X M δ r : ℝ) (h v : Velocity) : Prop :=
  ‖v‖ ≤ X+1 → f v ≤ M ∧ f (v+h) ≤ M ∧ increment f h v ≤ M*r^δ

theorem Stock.good (hf : Stock f ν₀ X B P M δ)
    (hu : r ≤ 1) (hh : ‖h‖ ≤ r) :
    ∀ᵐ v ∂volume, Good f X M δ r h v := by
  have he := value_ae hf.basic
  filter_upwards [he,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae he] with
    v hv hw hy
  change value f (v+h) = f (v+h) at hw
  have h₀ : ‖v‖ ≤ X+4 := by linarith
  have h₁ : ‖v+h‖ ≤ X+4 := by linarith [norm_add_le v h]
  rw [increment,← hv,← hw]
  refine ⟨(hf.local_data.1 _ h₀).2,(hf.local_data.1 _ h₁).2,
    (hf.local_data.2 _ h₀ _ h₁).trans ?_⟩
  rw [show v-(v+h) = -h by abel,norm_neg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hh hf.order.1.le) hf.nn

theorem together_local (hf : Density f) (hg : Good f X M δ r h v) (hx : ‖x‖ ≤ X)
    (hv : ‖v-x‖ ≤ 1) :
    together f h v w ≤ M * (r^δ * f w + increment f h w) := by
  obtain ⟨_,hy,hz⟩ := hg (by linarith [norm_sub_norm_le v x])
  exact (add_le_add (mul_le_mul_of_nonneg_right hz (hf.nonneg _))
    (mul_le_mul_of_nonneg_right hy (increment_nn _ _ _))).trans_eq (by ring)

theorem weighted_increment (hf : Stock f ν₀ X B P M δ)
    (hg : Good f X M δ r h w) (hx : ‖x‖ ≤ X)
    (hr : 0 < r) (hk : 0 < κ₀) (hw : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w) :
    increment f h w * ‖x-w‖^(-(2+ν₀)) ≤
      (M/κ₀*r^δ)*kernel f x (2+ν₀) w + increment f h w := by
  have hM := hf.nn
  rcases le_total ‖x-w‖ 1 with hd|hd
  · have h₀ : ‖w‖ ≤ X+1 := by
      rw [norm_sub_rev] at hd
      linarith [norm_sub_norm_le w x]
    have ht : κ₀ ≤ f w := by linarith [hw (by linarith)]
    have he := (hg h₀).2.2
    refine le_add_of_le_of_nonneg ?_ (increment_nn _ _ _)
    rw [kernel,norm_sub_rev w x,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact he.trans (le_trans (le_of_eq (by field_simp : M*r^δ = M/κ₀*r^δ*κ₀))
      (mul_le_mul_of_nonneg_left ht (by positivity)))
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (kernel_nn hf.basic _ _ _)) ?_
  exact mul_le_of_le_one_right (increment_nn _ _ _)
    (Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith [hf.positive]))

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
