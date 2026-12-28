import FengWangKac.LandauWalkStability
import FengWangKac.OrderedLogProduct

/-! # Product estimates retaining a single factor of the highest jet -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

theorem product_bound (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hi : I.length ≤ n)
    (hc : 0 ≤ C) (hb : ∀ J K : Word, J.length + K.length ≤ n →
      |partialD J f x| * |partialD K g x| ≤ C) :
    |partialD I (fun y => f y * g y) x| ≤ 2^n * C := by
  rw [Ordered.product (Ordered.jets_of_smooth n hf) (Ordered.jets_of_smooth n hg) hi]
  have ht (l : List Split) (hl : ∀ p ∈ l, p ∈ splits I) :
      |Ordered.terms f g l x| ≤ l.length * C := by
    induction l with
    | nil => simp [Ordered.terms]
    | cons p l ih =>
      have hp := (split_lengths (hl p (by simp))).2
      have hk := hb p.1 p.2 (hp.trans_le hi)
      have hq := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      change |partialD p.1 f x * partialD p.2 g x + Ordered.terms f g l x| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact (add_le_add hk hq).trans_eq (by simp [add_mul,add_comm])
  have h₀ := hb [] I (by simpa)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add h₀ (ht (splits I) (fun _ h => h))).trans ?_
  have hs : ((splits I).length : ℝ) + 1 = 2^I.length := by exact_mod_cast splits_length I
  rw [add_comm,← add_one_mul,hs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hc

def reaction (q f : Velocity → ℝ) (x : Velocity) := q x * (f x * f x)

theorem reaction_smooth (hq : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (reaction ψ f) := hq.mul (hf.mul hf)

theorem square_bound (hf : ContDiff ℝ ∞ f) (hi : I.length ≤ n) (hm : ‖bundle n f x‖ ≤ M)
    (hk : ∀ J : Word, J.length < n → |partialD J f x| ≤ K)
    (he : |f x| ≤ K) : |partialD I (fun y => f y * f y) x| ≤ 2^n * (K*M) := by
  have hK := (abs_nonneg _).trans he
  have hM := (norm_nonneg _).trans hm
  refine product_bound hf hf hi (by positivity) ?_
  intro J L hl
  by_cases hj : J.length < n
  · exact mul_le_mul (hk J hj) ((component (by omega : L.length ≤ n) _ _).trans hm)
      (abs_nonneg _) hK
  rw [show L = [] from List.length_eq_zero_iff.mp (by omega),nil,mul_comm]
  exact mul_le_mul he ((component (by omega : J.length ≤ n) _ _).trans hm) (abs_nonneg _) hK

end Walk

end Landau

end FengWangKac
