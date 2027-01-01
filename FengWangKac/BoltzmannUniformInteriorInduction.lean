import FengWangKac.BoltzmannUniformInteriorBarrier

/-! # Uniform estimates for every order on translated velocity strips -/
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
namespace UniformInterior

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {φ : ℕ → ℕ}

def Available (S : Scheme b γ f) (δ B d : ℝ) (n k : ℕ) :=
  ∃ M ≥ (1:ℝ), ∀ ⦃a T : ℝ⦄, 0 < a → a+δ ≤ T → T-a ≤ 1 →
    ∀ j, CeilingOn (S.path j) a T B → ∀ t ∈ Icc (a+δ) T,
    Ready n k d M (S.path j t)

theorem Available.supply {S : Scheme b γ f} (h : Available S δ B d n (7*k₀))
    (hδ : 0 < δ) (hk : Deep d k₀) :
    ∃ M ≥ (1:ℝ), ∀ ⦃a T : ℝ⦄, 0 < a → a+δ ≤ T → T-a ≤ 1 →
    ∀ j, CeilingOn (S.path j) a T B → ∀ t ∈ Icc (a+δ) T,
      Supply n k₀ d M (S.path j t) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨P,hP,hp⟩ := S.moments (7*k₀)
  let R := max M (max B P)
  have h₀ : M ≤ R := le_max_left _ _
  have h₁ : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : P ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hM.trans h₀,fun a T ha hT hT' j hj t ht => ?_⟩
  have ht' := Icc_subset_Icc_left (le_add_of_nonneg_right hδ.le) ht
  have hs := ha.le.trans ht'.1
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice j hs
  refine ⟨hM.trans h₀,fun v => ?_,⟨Relaxation.weight_int hf (by have := hk.pos; omega),
    (hp j t hs).trans h₂⟩,(hm ha hT hT' j hj t ht).mono h₀ le_rfl⟩
  rw [abs_of_pos (hf.density.pos v)]
  exact (hj t ht' v).trans h₁

theorem available (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) (hd : Margin d) (hg : 18*d ≤ 3+γ)
    (hw : ∀ j, Window (S.law j) d W) (hδ : 0 < δ)
    (B : ℝ) (n k : ℕ) : Available S δ B d n k := by
  induction n generalizing k δ with
  | zero =>
    refine ⟨1,le_rfl,fun _ _ _ _ _ _ _ _ _ xs _ hn => ?_⟩
    omega
  | succ n ih =>
    obtain ⟨k₀,hk,hk'⟩ := Deep.exists hd k
    obtain ⟨M,hM,hm⟩ := (ih (half_pos hδ) (7*k₀)).supply (half_pos hδ) hk
    obtain ⟨c,A,hl⟩ := CompactChaos.all_floor S hb
    have hc := (hl 0 0 le_rfl).amplitude
    have hA := (hl 0 0 le_rfl).exponent
    let U := threshold n k₀ (bundle k₀ M) W M (supplyCap f) γ c A d
    obtain ⟨Z,hZ,hz⟩ := stage n hd (half_pos hδ) U
    have hR : 1 ≤ bundle k₀ M :=
      (hM.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_left _ _)
    refine ⟨2*bundle k₀ M*Z,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hR) hZ,
      fun a T ha hT hT' j hj t ht => ?_⟩
    let r := a+δ/2
    have h₀ : 0 < r := by unfold r; positivity
    have h₁ : 0 ≤ T := by linarith
    have hr : r ≤ a+δ := by unfold r; linarith
    have hr' : a+δ-r = δ/2 := by unfold r; ring
    have hr₁ : T-r ≤ 1 := by unfold r; linarith
    obtain ⟨hs,he⟩ := scheme_strip S h₀ h₁ j
    have hf := (S.first_law j).folded
    have hs' := hs.op hs hf (S.kinetic j)
    have hsupply := hm ha (hr.trans hT) hT' j hj
    have hm' (s) (hh : s ∈ Icc r T) := hsupply s hh
    have ho := scheme_dissipates S h₀ h₁ j hc hA
      (fun s hs => (hl j s hs.1).lower) hd hg hk (hw j) hm'
    have ht' := Icc_subset_Icc_left hr ht
    have hp := fast_of_uniform hs.estimates ht'
    exact ((hsupply t ht').family hp (S.positive j (h₀.le.trans ht'.1))
      (hz hr' hT hr₁ _ _ hs hs' he ho t ht) hd hZ).ready hd hZ hk'

end UniformInterior
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
