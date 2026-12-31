import FengWangKac.BoltzmannHSEsShape

/-! # Spatial Leibniz rule for the signed collision -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
theorem diff_const (f : Velocity → ℝ) (p : ℝ) (ξ : Velocity) :
    ClassicalUpgrade.diff ξ p f = p⁻¹ • inc (p • ξ) f := by
  funext v
  simp only [ClassicalUpgrade.diff,inc,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem diff_pair (hf : Shape 8 4 L f) (hg : Shape 8 4 M g) (hγ : VerySoft γ)
    (hb : b.Folded) (hx : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1) :
    ClassicalUpgrade.diff ξ p (Decay.collision (full b γ) f g) =
      Decay.collision (full b γ) (ClassicalUpgrade.diff ξ p f) (Decay.translate (p • ξ) g) +
      Decay.collision (full b γ) f (ClassicalUpgrade.diff ξ p g) := by
  have h₀ := hf.mono le_rfl (show 3 ≤ 4 by decide) le_rfl
  have h₁ := hg.mono le_rfl (show 3 ≤ 4 by decide) le_rfl
  have hh := (displacement hx hp.1.le).trans hp.2
  rw [diff_const,diff_const,diff_const,h₀.product_rule h₁ hb hγ (k := 4) le_rfl hh,
    scale_left,scale_right,smul_add]

theorem product_error (hf : Shape 8 4 L f) (hg : Shape 8 4 M g) (hγ : VerySoft γ)
    (hb : b.Folded) (hx : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    |ClassicalUpgrade.diff ξ p (Decay.collision (full b γ) f g) v -
      (Decay.collision (full b γ) (HigherOrder.along ξ f) g v +
       Decay.collision (full b γ) f (HigherOrder.along ξ g) v)| ≤
      (258 * L * M * Decay.price 4 b γ)*p := by
  have hf' := hf.mono le_rfl (show 2 ≤ 4 by decide) le_rfl
  have hg' := hg.mono le_rfl (show 2 ≤ 4 by decide) le_rfl
  have hξ := displacement hx hp.1.le
  have hh := hξ.trans hp.2
  have h₁ := (hf.component hx).mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  have h₂ := (hg.component hx).mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  have h₃ : Shape 8 2 (M*p) (Decay.translate (p • ξ) g - g) :=
    (((hg.mono le_rfl (show 3 ≤ 4 by decide) le_rfl).step hh).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_left hξ hg.nonneg))
  have h₄ := (quotient_bound hf hx hp).gap_bound h₁ (hg'.shift hh) hg' hb hγ
    (shape_gap hf hx hp) h₃ v
  have h₅ := hf'.gap_bound hf' (quotient_bound hg hx hp) h₂ hb hγ hf'.trivial_gap
    (shape_gap hg hx hp) v
  rw [diff_pair hf hg hγ hb hx hp,Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq (by ring))

theorem Fast.product (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ)
    (hb : b.Folded) (hx : ‖ξ‖ ≤ 1) :
    HigherOrder.along ξ (Decay.collision (full b γ) f g) =
      Decay.collision (full b γ) (HigherOrder.along ξ f) g + Decay.collision (full b γ) f (HigherOrder.along ξ g) := by
  funext v
  obtain ⟨L,hf'⟩ := hf 8 4
  obtain ⟨M,hg'⟩ := hg 8 4
  obtain ⟨_,hh⟩ := hf.pair hg hγ hb 0 2
  have h₁ := hh.lim v ξ
  have h₂ := ratio_tendsto.const_mul (258 * L * M * Decay.price 4 b γ)
  have h₃ := le_of_tendsto_of_tendsto ((h₁.sub (tendsto_const_nhds (x :=
    Decay.collision (full b γ) (HigherOrder.along ξ f) g v + Decay.collision (full b γ) f (HigherOrder.along ξ g) v))).abs)
    h₂ (Eventually.of_forall (fun n => product_error hf' hg' hγ hb hx (ratio_mem n) v))
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at h₃
  exact h₃

theorem Fast.step (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ)
    (hb : b.Folded) (hx : ‖ξ‖ ≤ 1) :
    inc ξ (Decay.collision (full b γ) f g) =
      Decay.collision (full b γ) (inc ξ f) g +
      Decay.collision (full b γ) (Decay.translate ξ f) (inc ξ g) := by
  obtain ⟨L,hf'⟩ := hf 8 3
  obtain ⟨M,hg'⟩ := hg 8 3
  have h₁ := hf'.mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  have h₂ := hg'.mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  have hu : f - Decay.translate ξ f = (-1:ℝ) • inc ξ f := by
    funext v
    simp [inc,Decay.translate]
  have hv : g - Decay.translate ξ g = (-1:ℝ) • inc ξ g := by
    funext v
    simp [inc,Decay.translate]
  have he := h₁.gap (h₁.shift hx) h₂ (h₂.shift hx) hb hγ (k := 4) le_rfl
    (hu.symm ▸ (hf'.step hx).scale (-1)) (hv.symm ▸ (hg'.step hx).scale (-1))
  rw [hu,hv,scale_left,scale_right] at he
  funext v
  have hi := congrFun he v
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
  rw [inc,slide_collision,Pi.add_apply]
  linarith only [hi]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
