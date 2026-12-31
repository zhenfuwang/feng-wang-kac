import FengWangKac.BoltzmannHSLwpDense

/-! # Compact convergence of all smoothed marginals along the same subsequence -/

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
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ}

private theorem dense_uniform {E : Type*} [PseudoMetricSpace E] [SeparableSpace E] [Nonempty E]
    {S : ℕ → E → ℝ} {K : Set E} (hc : IsCompact K) (hL : 0 ≤ L)
    (h : ∀ n x y, dist (S n x) (S n y) ≤ L * dist x y)
    (hd : ∀ i, CauchySeq (fun n => S n (denseSeq _ i))) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K, dist (S m x) (S n x) ≤ ε := by
  let δ := ε / (4*(L+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : K ⊆ ⋃ i, ball (denseSeq E i) δ := by
    intro x _
    obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt x hδ
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover _ (fun _ => isOpen_ball) hu
  choose N hN using fun i => Metric.cauchySeq_iff.mp (hd i) (ε/2) (by positivity)
  refine ⟨T.sup N,fun m hm n hn x hx => ?_⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hT hx)
  have hs := Finset.le_sup (f := N) hi
  have ht := hN i m (hs.trans hm) n (hs.trans hn)
  have h₁ (j : ℕ) : dist (S j x) (S j (denseSeq E i)) ≤ ε/4 := by
    refine (h j _ _).trans ?_
    have hd' := (lt_div_iff₀ (show 0 < 4*(L+1) by positivity)).mp
      (show dist x (denseSeq E i) < δ from hx')
    linarith only [hd',dist_nonneg (x := x) (y := denseSeq E i)]
  refine (dist_triangle4 _ (S m (denseSeq E i)) (S n (denseSeq E i)) _).trans ?_
  rw [dist_comm (S n (denseSeq E i))]
  linarith only [ht,h₁ m,h₁ n]

theorem Chain.uniform (hz : Chain b γ f₀ I Z) (hs : Sampled Z φ)
    (hφ : StrictMono φ) (k m : ℕ) (T R : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (0:ℝ) T, ∀ V ∈ closedBall (0:Configuration k) R,
      |particleMollify m (block Z k (φ j) t) V - particleMollify m (block Z k (φ l) t) V| ≤ ε := by
  obtain ⟨L,hL⟩ := kernel_cost k m
  have hc : IsCompact (Icc (0:ℝ) T ×ˢ closedBall (0:Configuration k) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hp := price_nonneg b hL.nonneg I
  obtain ⟨N,hN⟩ := dense_uniform (S := fun j => sample Z (φ j) k m) hc
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hL.nonneg)
    (fun j => hz.sample_modulus hL (φ j)) (hs k m) hε
  refine ⟨max N (k+2),fun j hj l hl t ht V hv => ?_⟩
  have hgood (n) (hn : max N (k+2) ≤ n) : 2 ≤ φ n ∧ k+1 ≤ φ n := by
    have hu : n ≤ φ n := hφ.id_le n
    omega
  simpa only [sample,if_pos (hgood j hj),if_pos (hgood l hl),max_eq_left ht.1,Real.dist_eq] using
    hN j ((le_max_left _ _).trans hj) l ((le_max_left _ _).trans hl) (t,V) ⟨ht,hv⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
