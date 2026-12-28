import FengWangKac.LandauCutFirst

/-! # Matrix estimates from strictly lower derivatives of the density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def Decay (n m : ℕ) (A : ℝ) (f : Velocity → ℝ) :=
  ∀ I : Word, I.length ≤ n → ∀ x, |partialD I f x| ≤ A*weight m x

def LocalDecay (r : ℝ) (n m : ℕ) (A : ℝ) (f : Velocity → ℝ) :=
  ∀ I : Word, I.length ≤ n → ∀ x, ‖x‖ ≤ r → |partialD I f x| ≤ A*weight m x

theorem Decay.localize (h : Decay n N A f) (r : ℝ) : LocalDecay r n N A f :=
  fun I hi x _ => h I hi x

theorem Decay.weaken (h : Decay n N A f) (hi : k₀ ≤ n) (hj : j₀ ≤ N) :
    Decay k₀ j₀ A f := by
  have ha := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h [] (by simp) 0)) (weight_pos _ _)
  exact fun I hh x => (h I (hh.trans hi) x).trans (mul_le_mul_of_nonneg_left (weight_anti hj x) ha)

theorem higher_entry (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ε R f n⦄, 0 < ε → 0 < R → Supported f R → ContDiff ℝ ∞ f →
      Decay n 3 A f → ∀ i j, ∀ I : Word, I.length ≤ n+1 → ∀ x,
        |partialD I (entry ε f i j) x| ≤ C := by
  obtain ⟨K,hK,hk⟩ := kernel_near
  have := cost_nonneg
  refine ⟨4*K*A*cost+1,by positivity,?_⟩
  intro ε R f n he hr hs hf hb i j I hi x
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  cases I with
  | nil =>
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (bracket_ge_one x) (n := 1))).trans
      (potential (hk ε he i j).1 (by decide) hK.le ha.le (hb [] (by simp)) x)
  | cons k I =>
    rw [entry_derivative he hr hs hf]
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (bracket_ge_one x) (n := 2))).trans
      (potential ((hk ε he i j).2 k) le_rfl hK.le ha.le (hb I (Nat.le_of_succ_le_succ hi)) x)

end Cut

end Landau

end FengWangKac
