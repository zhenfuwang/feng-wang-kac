import FengWangKac.BoltzmannHSEctFar

/-! # Changing the localization radius by matching the gradient of the weight -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
theorem match_square (hr : 0 < r) (ha : r ≤ a) (x y : Velocity) :
    ∃ z, ∀ v, square a (v-y)/square a (x-y) ≤ square r (v-z)/square r (x-z) := by
  let F : ℝ → ℝ := fun b => b*square a (x-y) - square r (b • (x-y))
  have hF : Continuous F := by unfold F square; fun_prop
  have h₀ : F 0 ≤ 0 := by simp [F,(square_pos hr _).le]
  have h₁ : 0 ≤ F 1 := by
    simp only [F,one_smul,one_mul,square]
    nlinarith
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show (0:ℝ) ∈ Icc (F 0) (F 1) from ⟨h₀,h₁⟩)
  have hm : square r (b • (x-y)) = b*square a (x-y) := (sub_eq_zero.mp he).symm
  refine ⟨x-b • (x-y),fun v => ?_⟩
  rw [sub_sub_cancel,show v-(x-b • (x-y)) = (v-x)+b • (x-y) by abel,
    div_le_div_iff₀ (square_pos (hr.trans_le ha) _) (square_pos hr _),hm,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (square_pos (hr.trans_le ha) _).le
  rw [show v-y = (v-x)+(x-y) by abel]
  unfold square at hm ⊢
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right]
  linarith only [hm,mul_le_mul_of_nonneg_right hb.2 (sq_nonneg ‖v-x‖)]

def focused (n : ℕ) (a r : ℝ) (y : Velocity) (f : Velocity → ℝ) (x : Velocity) :=
  shade n a y x * sample (CapMass.cap r) f x

def Peak (n : ℕ) (a r : ℝ) (y : Velocity) (f : Velocity → ℝ) (x : Velocity) : Prop :=
  ∀ z, focused n a r y f z ≤ focused n a r y f x

theorem Peak.move (hx : Peak n a r y f x) (hr : 0 < a) (z : Velocity) :
    sample (CapMass.cap r) f z ≤ (square a (z-y)/square a (x-y))^n * sample (CapMass.cap r) f x := by
  have hh := hx z
  refine (mul_le_mul_iff_right₀ (shade_pos hr n z y)).mp (hh.trans_eq ?_)
  rw [focused,← mul_assoc]
  congr 1
  rw [shade,shade,← mul_pow]
  congr 1
  have ha := square_pos hr (x-y)
  have hb := square_pos hr (z-y)
  field_simp

theorem Peak.local_peak (h : Peak n a r y f x) (hf : Density f) (hr : 0 < r) (ha : r ≤ a) :
    ∃ z, LocalPeak n r z f x := by
  obtain ⟨z,hz⟩ := match_square hr ha x y
  refine ⟨z,fun v => ?_⟩
  have ha' := hr.trans_le ha
  have hn := CapMass.cap_nonneg hf r x
  have h₁ := square_pos ha' (x-y)
  have h₂ := square_pos ha' (v-y)
  have h₃ := square_pos hr (x-z)
  have h₄ := square_pos hr (v-z)
  have hv := (h.move ha' v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg h₂.le h₁.le) (hz v) n) hn)
  rw [focus,focus]
  refine (mul_le_mul_of_nonneg_left hv (shade_pos hr n v z).le).trans_eq ?_
  rw [← mul_assoc,shade,shade,← mul_pow]
  congr 2
  field_simp
end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
