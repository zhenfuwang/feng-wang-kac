import FengWangKac.BoltzmannHSLmPriceBound

/-! # Common moments and Fisher bounds on all positive times -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

namespace Scheme

variable (S : Scheme b γ f)

theorem conserved (n : ℕ) (ht : 0 ≤ t) : SameMoments (S.path n t) f := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  have h := LongTime.moments hu (S.first_law n).folded (S.kinetic n) (right_mem_Icc.mpr ht)
  rwa [S.initial n] at h

theorem information (n : ℕ) (ht : 0 ≤ t) :
    Fisher.information (S.path n t) ≤ Fisher.information f := by
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  have he := Fisher.regular_global (S.regular n) hp (S.kinetic n) (S.gap n) (square γ n)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa only [S.initial] using he

theorem cubic (n : ℕ) (ht : 0 ≤ t) :
    Expected volume (fun v => S.path n t v ^ 3) (Fisher.cubicCap f) := by
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  have hi := Fisher.regular_cubic hu hp (S.kinetic n) (S.gap n) (square γ n)
    (right_mem_Icc.mpr ht)
  rwa [S.initial] at hi

theorem moments (k : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ t ≥ 0, moment k (S.path n t) ≤ K := by
  obtain ⟨M,hM,h⟩ := Uniform.fisher_increment S.soft k (Fisher.information f) (moment 2 f)
  refine ⟨|moment (2*(k+6)) f| + M,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  have he := h hp (Ioc_subset_Icc_self (exponent_range S.below n)) (S.gap n) (square γ n)
    hu (by rw [S.initial]) (by rw [S.initial]) t (right_mem_Icc.mpr ht)
  rw [S.initial n] at he
  exact (Uniform.moment_le (hu.slice t (right_mem_Icc.mpr ht))
    (by omega : 0 < 2*(k+6)) (by omega)).trans (he.trans (add_le_add (le_abs_self _) le_rfl))

theorem translates (n : ℕ) (ht : 0 ≤ t) :
    TranslationBound (S.path n t) (1 + Fisher.information f) := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  exact translation (Appendix.slice_c1 hs)
    (Fisher.Temporal.slope_expected hs (S.information n ht))

theorem approximate (n : ℕ) (ht : 0 ≤ t) (ha : 0 < a) :
    velocityL1 (blur a (S.path n t)) (S.path n t) ≤
      (1 + Fisher.information f) * (2*√a) := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  exact (S.translates n ht).approximate hs.density hs.continuous ha

theorem blurred (ha : 0 < a) :
    ∃ M, ∀ n, ∀ t ≥ 0, Expected volume (Relaxation.weight 3 (blur a (S.path n t))) M := by
  obtain ⟨K,_,hk⟩ := S.moments 3
  refine ⟨8 * (moment 3 (thermal a 0) * K),?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  obtain ⟨hf,hh⟩ := (third_slice hs).convolution ha
  exact ⟨hf.integrable,hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hk n t ht) (moment_nonneg (thermal_density ha 0) _)) (by norm_num))⟩

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
