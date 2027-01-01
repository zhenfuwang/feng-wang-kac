import FengWangKac.BoltzmannThermalTailGuard

/-! # Closing the cubic estimate without assuming any propagated Fisher bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem Guard.start (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hi : Decay f P (X/2^P)) : Decay f P X := by
  have hP : 0 < P := by linarith only [h.power]
  have he := (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hP).le
  intro M hM
  exact (hi M hM).trans (mul_le_mul_of_nonneg_right
    (div_le_self (zero_le_one.trans h.level) he) (by positivity))

/-- The ceiling is chosen before any bounds on the peak or derivatives of the data. -/
theorem Guard.bootstrap (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hz : Low u b γ T K P X V₀) :
    ∀ t ∈ Icc 0 T, (∫ v, u₀ t v ^ 3) < cube P X+1 := by
  have hx := zero_lt_one.trans_le h.level
  have hf : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have h₁ := (cubic hf h.power (h.start hi) hx).le
  intro t ht
  by_contra! hn
  have hz₀ : (∫ v, u₀ 0 v ^ 3) < cube P X+1 := by
    rw [he]
    exact h₁.trans_lt (lt_add_one _)
  obtain ⟨r,hr,he',hr'⟩ := Backward.first_zero
    (((cubic_cont hu).mono (Icc_subset_Icc_right ht.2)).sub
      (continuousOn_const (c := cube P X+1))) (sub_neg.mpr hz₀) (sub_nonneg.mpr hn) ht.1
  have hw : (∫ v, u₀ r v ^ 3) = cube P X+1 := sub_eq_zero.mp he'
  have hr₀ : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
  have hm (s) (hs : s ∈ Icc (0:ℝ) r) : (∫ v, u₀ s v ^ 3) ≤ cube P X+1 := by
    rcases hs.2.eq_or_lt with hsr|hsr
    · rw [hsr,hw]
    exact (sub_neg.mp (hr' s ⟨hs.1,hsr⟩)).le
  have hd := h.seed hl (restrict_solution hu hr₀) he hi hN (hz.restrict hr₀.2) hm
  have hb' := cubic (hl.density _ hr.1.le) h.power
    (hd.propagate hl hb (right_mem_Icc.mpr hr.1.le)) hx
  have hj : (∫ v, u r v ^ 3) = ∫ v, u₀ r v ^ 3 := by
    apply integral_congr_ae
    filter_upwards [hl.agreement hu he hr₀] with v hv
    rw [hv]
  exact (lt_add_one _).not_ge (hw.symm.trans_le (hj.symm.trans_le hb'.le))

theorem Guard.interval (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hz : Low u b γ T K P X V₀) :
    ∀ t ∈ Icc 0 T, Decay (u t) P X := by
  have hc := h.bootstrap hl hb hu he hi hN hz
  exact fun t ht => (h.seed hl hu he hi hN hz (fun _ hy => (hc _ hy).le)).propagate hl hb ht

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
