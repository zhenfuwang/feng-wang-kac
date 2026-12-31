import FengWangKac.BoltzmannHSEwScheme

/-! # Smoothing by induction on spatial order -/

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
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
def CeilingOn (u : ℝ → Velocity → ℝ) (a T B : ℝ) :=
  ∀ t ∈ Icc a T, ∀ v, u t v ≤ B

def Prepared (S : Scheme b γ f) (a τ T B d : ℝ) (n k : ℕ) :=
  ∃ M ≥ (1:ℝ), ∀ j, CeilingOn (S.path j) a T B → ∀ t ∈ Icc τ T,
    Ready n k d M (S.path j t)

theorem Prepared.supply {S : Scheme b γ f} (h : Prepared S a τ T B d n (7*k₀))
    (ha : 0 < a) (hτ : a ≤ τ) (hk : Deep d k₀) :
    ∃ M ≥ (1:ℝ), ∀ j, CeilingOn (S.path j) a T B → ∀ t ∈ Icc τ T,
      Supply n k₀ d M (S.path j t) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨P,hP,hp⟩ := S.moments (7*k₀)
  let R := max M (max B P)
  have h₀ : M ≤ R := le_max_left _ _
  have h₁ : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : P ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hM.trans h₀,fun j hj t ht => ?_⟩
  have ht' := Icc_subset_Icc_left hτ ht
  have hs := ha.le.trans ht'.1
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice j hs
  refine ⟨hM.trans h₀,fun v => ?_,⟨Relaxation.weight_int hf (by have := hk.pos; omega),
    (hp j t hs).trans h₂⟩,(hm j hj t ht).mono h₀ le_rfl⟩
  rw [abs_of_pos (hf.density.pos v)]
  exact (hj t ht' v).trans h₁

theorem ready_induction (S : Scheme b γ f) (hd : Margin d) (hg : 18*d ≤ 3+γ)
    (hw : ∀ j, Window (S.law j) d W) (ha : 0 < a) (hτ : a < τ) (hT : τ ≤ T)
    (B : ℝ) (n k : ℕ) : Prepared S a τ T B d n k := by
  induction n generalizing k τ with
  | zero =>
    refine ⟨1,le_rfl,fun _ _ _ _ xs _ hn => ?_⟩
    omega
  | succ n ih =>
    obtain ⟨k₀,hk,hk'⟩ := Deep.exists hd k
    obtain ⟨r,hr,hr'⟩ := exists_between hτ
    have h₀ := ha.trans hr
    have h₁ := (h₀.trans hr').le.trans hT
    obtain ⟨M,hM,hm⟩ := (ih hr (hr'.le.trans hT) (7*k₀)).supply ha hr.le hk
    obtain ⟨c,hc,A,hA,hl⟩ := scheme_floor S h₁
    let U := threshold n k₀ (bundle k₀ M) W M (supplyCap f) γ c A d
    obtain ⟨Z,hZ,hz⟩ := interior_stage n hd hr' hT U
    have hR : 1 ≤ bundle k₀ M :=
      (hM.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_left _ _)
    refine ⟨2*bundle k₀ M*Z,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hR) hZ,fun j hj t ht => ?_⟩
    obtain ⟨hs,he⟩ := scheme_strip S h₀ h₁ j
    have hf := (S.first_law j).folded
    have hs' := hs.op hs hf (S.kinetic j)
    have hsupply := hm j hj
    have hm' (s) (hh : s ∈ Icc r T) := hsupply s hh
    have ho := scheme_dissipates S h₀ h₁ j hc hA (hl j) hd hg hk (hw j) hm'
    have ht' := Icc_subset_Icc_left hr'.le ht
    have hp := fast_of_uniform hs.estimates ht'
    exact ((hsupply t ht').family hp (S.positive j (h₀.le.trans ht'.1))
      (hz _ _ hs hs' he ho t ht) hd hZ).ready hd hZ hk'


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
