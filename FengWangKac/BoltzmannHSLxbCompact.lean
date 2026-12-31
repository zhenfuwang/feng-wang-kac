import FengWangKac.BoltzmannHSLxaTransfer

/-! # Static total variation compactness at bounded energy and Fisher information -/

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

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

variable {F₂ : ℕ → Configuration k → ℝ}
open TopologicalSpace Metric

theorem variation_compact (hl : ∀ n, FisherLaw (F₂ n) I)
    (he : ∀ n, Expected volume (fun V => FengWangKac.energy V * F₂ n V) M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => embed (F₂ (φ n))) := by
  choose L hL using kernel_cost k
  let X (n : ℕ) (p : ℕ × ℕ) :=
    particleMollify p.1 (F₂ n) (denseSeq _ p.2)
  have hc : IsCompact {w : ℕ × ℕ → ℝ | ∀ p, w p ∈ Icc (-L p.1) (L p.1)} :=
    isCompact_pi_infinite (s := fun p : ℕ × ℕ => Icc (-L p.1) (L p.1)) (fun _ => isCompact_Icc)
  have hx (n) : X n ∈ {w : ℕ × ℕ → ℝ | ∀ p, w p ∈ Icc (-L p.1) (L p.1)} :=
    fun p => abs_le.mp ((hl n).smoothed_le (hL p.1) _)
  obtain ⟨z,_,φ,hφ,ht⟩ := hc.tendsto_subseq hx
  refine ⟨φ,hφ,Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨m,R,hR,δ,hδ,hb⟩ := parameters k I M hε
  have hs := (hL m).nonneg
  let ρ := δ / (4*(L m+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  let A := closedBall (0:Configuration k) R
  have hu : A ⊆ ⋃ i, ball (denseSeq (Configuration k) i) ρ := by
    intro V _
    obtain ⟨i,hi⟩ := (denseRange_denseSeq _).exists_dist_lt V hρ
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨T,hT⟩ := (isCompact_closedBall _ _).elim_finite_subcover _ (fun _ => isOpen_ball) hu
  choose N hN using fun i => Metric.cauchySeq_iff.mp
    (tendsto_pi_nhds.mp ht (m,i)).cauchySeq (δ/2) (half_pos hδ)
  refine ⟨T.sup N,fun n hn l hl' => ?_⟩
  rw [dist_embed (hl _).integrable (hl _).integrable]
  refine ((hl (φ n)).local_gap (hl (φ l)) (he _) (he _) hR hδ (m := m) ?_).trans_lt hb
  intro V hv
  obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp (hT hv)
  have hsup := Finset.le_sup (f := N) hi
  have hh := hN i n (hsup.trans hn) l (hsup.trans hl')
  rw [Real.dist_eq] at hh
  change |particleMollify m (F₂ (φ n)) (denseSeq _ i) -
    particleMollify m (F₂ (φ l)) (denseSeq _ i)| < δ / 2 at hh
  have hd := (lt_div_iff₀ (show 0 < 4*(L m+1) by positivity)).mp
    (show dist V (denseSeq _ i) < ρ from hv')
  have hstep (j : ℕ) : |particleMollify m (F₂ (φ j)) V -
      particleMollify m (F₂ (φ j)) (denseSeq _ i)| ≤ δ/4 := by
    rw [← Real.norm_eq_abs]
    refine ((hl _).space_smoothed (hL m) _ _).trans ?_
    rw [← dist_eq_norm]
    linarith only [hd,dist_nonneg (x := V) (y := denseSeq _ i)]
  rw [abs_lt] at hh
  rw [abs_le]
  have h₁ := abs_le.mp (hstep n)
  have h₂ := abs_le.mp (hstep l)
  constructor <;> linarith only [h₁,h₂,hh]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
