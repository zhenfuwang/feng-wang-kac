import FengWangKac.BoltzmannHSEvBounds

/-! # Selection of a global Hölder contact with all directions active -/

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
def Testable (n : ℕ) (a T : ℝ) (xs : List Velocity)
    (t : ℝ) (_v : Velocity) (h : ℝ) (ξ : Velocity) : Prop :=
  Fits xs 1 ∧ xs.length = n ∧ t ∈ Icc a T ∧ h ∈ Ioc (0:ℝ) 1 ∧ ‖ξ‖ ≤ h

def Upper (u : ℝ → Velocity → ℝ) (n : ℕ) (a T d B : ℝ) : Prop :=
  ∀ xs t v h ξ, Testable n a T xs t v h ξ → score u a d xs t v h ξ ≤ B

theorem represent (ht : Testable n a T xs t v h ξ) (hv : ‖v‖ ≤ R) (hr : r ≤ h)
    (u : ℝ → Velocity → ℝ) (d : ℝ) :
    ∃ p ∈ box n a T R r, value u a d p = score u a d xs t v h ξ := by
  obtain ⟨hw,hn,ht',hh,hx⟩ := ht
  subst n
  obtain ⟨y,hy,rfl⟩ := unit_step hh.1 hx
  have he : xs.get ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hw _ (List.get_mem _ _)
  refine ⟨(t,v,h,y,xs.get),⟨ht',?_,⟨hr,hh.2⟩,?_,he⟩,?_⟩
  · simpa only [mem_closedBall,dist_zero_right] using hv
  · simpa only [mem_closedBall,dist_zero_right] using hy
  simp only [value,List.ofFn_get]

theorem winner (hu : Stable (Icc a T) u) (hd : Margin d)
    (hB : 0 < B) (hh : ¬ Upper u n a T d B) :
    ∃ xs t v h ξ, Testable n a T xs t v h ξ ∧
      B < score u a d xs t v h ξ ∧ Upper u n a T d (score u a d xs t v h ξ) := by
  obtain ⟨K,hK,hk⟩ := slope_decay hu hd n
  let R := K / B
  let r := (B/K)^d⁻¹
  have hr : 0 < r := by unfold r; positivity
  have h₀ (xs t v h ξ) (ht : Testable n a T xs t v h ξ)
      (hb : B ≤ score u a d xs t v h ξ) :
      ∃ p ∈ box n a T R r, value u a d p = score u a d xs t v h ξ := by
    obtain ⟨hw,hl,ht',hh',hx⟩ := ht
    obtain ⟨hv,hi⟩ := confine hd hK hB hh' (hb.trans (hk _ hw hl _ ht' _ _ hh' _ hx))
    exact represent (n := n) (a := a) (T := T) (xs := xs) (t := t) (h := h) (ξ := ξ)
      ⟨hw,hl,ht',hh',hx⟩ hv hi u d
  unfold Upper at hh
  push Not at hh
  obtain ⟨xs,t,v,h,ξ,ht,hb⟩ := hh
  obtain ⟨p,hp,he⟩ := h₀ _ _ _ _ _ ht hb.le
  obtain ⟨q,hq,hmax⟩ := (box_compact n a T R r).exists_isMaxOn ⟨p,hp⟩ (joint hu hd hr R n)
  have hl : B < value u a d q := hb.trans_le (he.ge.trans (hmax hp))
  obtain ⟨s,w,y,z,e⟩ := q
  obtain ⟨hs,_,hy,hz,he'⟩ := hq
  have hh' : y ∈ Ioc (0:ℝ) 1 := ⟨hr.trans_le hy.1,hy.2⟩
  have hz' : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
  refine ⟨List.ofFn e,s,w,y,y • z,⟨unit_list (norm_each he'),List.length_ofFn,hs,hh',
    displacement hz' hh'.1.le⟩,hl,?_⟩
  intro ys t' v' h' ξ' ht'
  rcases le_total (score u a d ys t' v' h' ξ') B with h₁|h₁
  · exact h₁.trans hl.le
  obtain ⟨p',hp',he''⟩ := h₀ _ _ _ _ _ ht' h₁
  exact he''.ge.trans (hmax hp')


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
