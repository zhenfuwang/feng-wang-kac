import FengWangKac.LandauCutMatrixFirst
import FengWangKac.LandauCutMultiplier

/-! # Uniform higher derivatives of the cutoff and the source -/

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

theorem square_cutoff (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ (1:ℝ), ∀ I : Word, I.length ≤ n → ∀ x,
      |partialD I (fun y => bernsteinCutoff R y ^ 2) x| ≤ K := by
  obtain ⟨L,hL,hl⟩ := cutoff_bound n
  refine ⟨2^n*(L*L),by positivity,?_⟩
  intro R hr I hi x
  simp only [sq]
  refine product_bound (bernsteinCutoff_smooth _) (bernsteinCutoff_smooth _) hi
    (by positivity) fun J K h => ?_
  exact mul_le_mul (hl _ hr J (by omega) x) (hl _ hr K (by omega) x) (abs_nonneg _) hL.le

theorem source_bound (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ (1:ℝ), ∀ x, ∀ I : Word, I.length ≤ n →
      |partialD I (source R) x| ≤ K := by
  obtain ⟨L,hL,hl⟩ := square_cutoff n
  refine ⟨8*π*L,by positivity,?_⟩
  intro R hr x I hi
  unfold source
  rw [scale_word (f := fun y => bernsteinCutoff R y ^ 2) ((bernsteinCutoff_smooth _).pow 2),
    abs_mul,abs_of_pos (by positivity : 0 < 8*π)]
  exact mul_le_mul_of_nonneg_left (hl _ hr I hi x) (by positivity)

def EntryBounds (n : ℕ) (A ε : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∀ i j, ∀ I : Word, I.length ≤ n → |partialD I (entry ε f i j) x| ≤ A

theorem higher_matrix (n : ℕ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f x⦄, 0 < ε → 1 ≤ R → Data (2*R) B f →
      EntryBounds n A ε f x → ∀ i j, ∀ I : Word, I.length ≤ n →
        |partialD I (matrix ε R f i j) x| ≤ K := by
  obtain ⟨L,hL,hl⟩ := square_cutoff n
  refine ⟨2^n*(L*A),by positivity,?_⟩
  intro ε R B f x he hr hf h i j I hi
  have hR := zero_lt_one.trans_le hr
  have hg := entry_smooth he (by positivity) hf.support hf.smooth.continuous i j
  refine product_bound (f := fun y => bernsteinCutoff R y ^ 2)
    ((bernsteinCutoff_smooth _).pow 2) hg hi (by positivity) fun J K hj => ?_
  exact mul_le_mul (hl _ hr J (by omega) x) (h i j K (by omega)) (abs_nonneg _) hL.le

end Cut

end Landau

end FengWangKac
