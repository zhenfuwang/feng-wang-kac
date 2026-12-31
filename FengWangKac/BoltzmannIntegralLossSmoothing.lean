import FengWangKac.BoltzmannIntegralLossIteration
import FengWangKac.BoltzmannSuperlevelSingular

/-! # Instantaneous smoothing from a time integral of the velocity potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open Partial Partial.Smoothing

/-- The majorant may diverge near either endpoint. The bound is uniform
on every subinterval separated from the left endpoint. -/
theorem smoothing (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : 0 < d) (h : Majorant u γ s T Z) :
    ∃ M > (0:ℝ), ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  by_cases ht : s ≤ T
  · obtain ⟨r,hr,hr'⟩ := h.short ht b
    have hp := lt_min hd hr
    obtain ⟨M,hM,hm⟩ := uniform hl hb hp
    refine ⟨M,hM,fun t ht' => ?_⟩
    have h₁ : s ≤ t-min d r := by linarith only [ht'.1,min_le_left d r]
    obtain ⟨H,hh⟩ := hr' (t-min d r) t h₁ (sub_le_self _ hp.le) ht'.2
      (by linarith only [min_le_right d r])
    exact hm _ _ H (hs.trans h₁) hh t ⟨(sub_add_cancel _ _).le,le_rfl⟩
  exact ⟨1,one_pos,fun _ h' => (ht ((le_add_of_nonneg_right hd.le).trans
    (h'.1.trans h'.2))).elim⟩

def LeftTest (u : ℝ → Velocity → ℝ) (γ T : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ Z, Majorant u γ s T Z

theorem LeftTest.height (h : LeftTest u γ T) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) : SliceBound.FiniteHeight (u T) := by
  obtain ⟨s,hs,Z,hZ⟩ := h
  obtain ⟨M,hM,hm⟩ := smoothing hl hb hs.1 (sub_pos.mpr hs.2) hZ
  exact ⟨M,hM.le,hm _ ⟨(add_sub_cancel _ _).le,le_rfl⟩⟩

theorem majorant_of_bounded (hl : S.Limit φ u) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hh : ∀ t ∈ Ioc s T, ∀ᵐ v ∂volume, u t v ≤ M) :
    ∃ Z, Majorant u γ s T Z := by
  have hj : -γ < 3 := by linarith only [S.soft.1]
  refine ⟨fun _ => CapMass.budget (max (π*4/3*M) 1) 3 (-γ),
    integrableOn_const measure_Ioc_lt_top.ne,
    ae_of_all _ (fun _ => (CapMass.budget_pos (le_max_right _ 1) hj).le),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hf := hl.density _ (hs.trans ht.1.le)
  exact loss_bound hf S.soft hj (CapMass.of_bounded hf (hh _ ht) hM le_rfl)

theorem left_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < T) :
    LeftTest u γ T ↔ LocallyBounded u T := by
  refine ⟨fun h => (regular_height_iff hl hb hc ht).mpr (h.height hl hb),?_⟩
  rintro ⟨d,hd,M,hM,hm⟩
  let s := max 0 (T-d)
  have hs : s ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  refine ⟨s,hs,majorant_of_bounded hl hs.1 hM.le (fun y hy => hm y ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hy.1,show T-d ≤ s from le_max_right _ _],
    by linarith only [hy.2,hd]⟩

theorem singular_eq (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    singular u = {t | 0 < t ∧ ∀ s ∈ Ico (0:ℝ) t, ∀ Z, ¬ Majorant u γ s t Z} := by
  ext t
  simp only [singular,mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [← left_iff hl hb hc ht]
  simp [LeftTest]

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
