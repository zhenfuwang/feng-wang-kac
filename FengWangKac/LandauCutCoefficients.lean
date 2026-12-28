import FengWangKac.LandauCutMatrixHigh

/-! # Uniform jet dissipation from the convolution estimates -/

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

theorem coefficients (n : ℕ) (ha : 0 < A) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f x⦄, 0 < ε → 1 ≤ R → Data (2*R) B f →
      First ε f C → EntryBounds n A ε f x →
      Coefficients n K (bernsteinCutoff R x) (matrix ε R f) (source R) x := by
  obtain ⟨L,hL,hl⟩ := first_matrix hc
  obtain ⟨M,hM,hm⟩ := higher_matrix n ha
  obtain ⟨N,hN,hn⟩ := source_bound n
  refine ⟨L+M+N,by positivity,?_⟩
  intro ε R B f x he hr hf h h'
  exact ⟨fun i j k => (hl he hr hf h x i j k).trans (mul_le_mul_of_nonneg_right
    (by linarith) (bernsteinCutoff_range R x).1),
    fun i j I hi => (hm he hr hf h' i j I hi).trans (by linarith),
    fun I hi => (hn _ hr x I hi).trans (by linarith)⟩

theorem uniform_dissipation (hn : 0 < n) (ha : 0 < A) (hm : 0 < M) (hC : 0 < C)
    (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f x S m₀⦄, 0 < ε → 1 ≤ R → Data (2*R) B f →
      Frame ε f x S → Coercive c x S → First ε f C →
      Prior n m₀ M f x → EntryBounds n A ε f x →
      Dissipates n m₀ K (bernsteinCutoff R x) S f (rhs ε R f) x := by
  obtain ⟨L,hL,hl⟩ := coefficients n ha hC
  obtain ⟨K,hK,hk⟩ := dissipates hn hm hL hc
  exact ⟨K,hK,fun _ _ _ _ _ _ _ he hr hf hS hs h hp hb =>
    hk he (zero_lt_one.trans_le hr) hf hS hs hp (hl he hr hf h hb)⟩

end Cut

end Landau

end FengWangKac
