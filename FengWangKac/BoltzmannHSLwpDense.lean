import FengWangKac.BoltzmannHSLwpEnergy

/-! # A single subsequence for every marginal order and every smoothing radius -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open TopologicalSpace Metric
variable {Z : ∀ n, ℝ → State n}
variable {φ ψ : ℕ → ℕ}

/-- Smoothing is used only to take limits. We sample on a countable dense set
and use the same subsequence at every level. -/
def sample (Z : ∀ n, ℝ → State n) (n : ℕ) (k m : ℕ)
    (x : ℝ × Configuration k) : ℝ :=
  if 2 ≤ n ∧ k+1 ≤ n then particleMollify m (block Z k n (max x.1 0)) x.2 else 0

def Sampled (Z : ∀ n, ℝ → State n) (φ : ℕ → ℕ) :=
  ∀ k m i, CauchySeq (fun n => sample Z (φ n) k m (denseSeq _ i))

theorem kernel_cost (k m : ℕ) : ∃ L, TestBound (particleBump (N := k) m) L :=
  test_bound ((particleBump_smooth m).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) (particleBump_compact _)

theorem Chain.sample_bound (hz : Chain b γ f₀ I Z)
    {m : ℕ} (h : TestBound (particleBump (N := k) m) L)
    (n : ℕ) (x : ℝ × Configuration k) : |sample Z n k m x| ≤ L := by
  rw [sample]
  split_ifs with he
  · exact (hz.member he.1 (Nat.le_of_succ_le he.2) (le_max_right _ _)).smoothed_le h _
  simpa using h.nonneg

theorem Chain.subsequence (hz : Chain b γ f₀ I Z) (ψ : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Sampled Z (ψ ∘ φ) := by
  choose L hL using kernel_cost
  let M (a : ℕ × ℕ × ℕ) := L a.1 a.2.1
  let X (n : ℕ) (a : ℕ × ℕ × ℕ) :=
    sample Z (ψ n) a.1 a.2.1 (denseSeq _ a.2.2)
  have hc : IsCompact {w : ℕ × ℕ × ℕ → ℝ | ∀ a, w a ∈ Icc (-M a) (M a)} :=
    isCompact_pi_infinite (s := fun a => Icc (-M a) (M a)) (fun _ => isCompact_Icc)
  have hx (n) : X n ∈ {w : ℕ × ℕ × ℕ → ℝ | ∀ a, w a ∈ Icc (-M a) (M a)} :=
    fun a => abs_le.mp (hz.sample_bound (hL _ _) _ _)
  obtain ⟨z,_,φ,hφ,ht⟩ := hc.tendsto_subseq hx
  exact ⟨φ,hφ,fun k m i => (tendsto_pi_nhds.mp ht (k,m,i)).cauchySeq⟩

theorem Chain.sample_modulus (hz : Chain b γ f₀ I Z)
    {m : ℕ} (h : TestBound (particleBump (N := k) m) L)
    (n : ℕ) (x y : ℝ × Configuration k) :
    dist (sample Z n k m x) (sample Z n k m y) ≤
      (k*price b L I + L)*dist x y := by
  have hL := h.nonneg
  have hp := price_nonneg b hL I
  simp only [sample]
  split_ifs with he
  · let Y := block Z k n (max y.1 0)
    refine (dist_triangle _ (particleMollify m Y x.2) _).trans ?_
    rw [add_mul,dist_eq_norm,dist_eq_norm]
    apply add_le_add
    · refine (hz.time_smoothed he.1 he.2 (le_max_right _ _) (le_max_right _ _) h _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [← Real.dist_eq]
      exact le_max_left _ _
    · refine ((hz.member he.1 (Nat.le_of_succ_le he.2) (le_max_right _ _)).space_smoothed h _ _).trans
        (mul_le_mul_of_nonneg_left ?_ hL)
      rw [← dist_eq_norm]
      exact le_max_right _ _
  rw [dist_self]
  positivity

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
