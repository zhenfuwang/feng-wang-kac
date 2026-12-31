import FengWangKac.BoltzmannHSLwpCover

/-! # Local uniform Cauchy estimates for all orders in total variation -/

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

open Metric Sums
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ}

theorem parameters (k : ℕ) (I K : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ R > (0:ℝ), ∃ δ > (0:ℝ),
      (scale m * (k*I) + scale m * (k*I)) +
      ((R^2)⁻¹ * (K+K) + δ * volume.real (closedBall (0:Configuration k) R)) < ε := by
  have h₀ : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((h₀.mul_const (k*I)).add (h₀.mul_const (k*I))).add (h₀.mul_const (K+K))
  simp only [zero_mul,zero_add] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let R := √((m:ℝ)+1)
  have hr : 0 < R := by unfold R; positivity
  have hs : (R^2)⁻¹ = scale m := by unfold scale R; rw [Real.sq_sqrt (by positivity),one_div]
  let v := volume.real (closedBall (0:Configuration k) R)
  have hv : Tendsto (fun j => (scale m*(k*I) + scale m*(k*I)) +
      (scale m * (K+K) + scale j * v)) atTop
      (𝓝 (scale m*(k*I) + scale m*(k*I) + scale m*(K+K))) := by
    simpa only [zero_mul,add_zero] using (((h₀.mul_const v).const_add (scale m*(K+K))).const_add
      (scale m*(k*I)+scale m*(k*I)))
  obtain ⟨j,hj⟩ := (hv.eventually (gt_mem_nhds hm)).exists
  exact ⟨m,R,hr,scale j,scale_pos _,by rw [hs]; exact hj⟩

def variation (F G : Configuration n → ℝ) := ∫ V, |F V-G V|

def CauchyOnCompacts (Z : ∀ n, ℝ → State n) (φ : ℕ → ℕ) :=
  ∀ (k : ℕ) (T : ℝ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N,
    ∀ t ∈ Icc (0:ℝ) T, variation (block Z k (φ j) t) (block Z k (φ l) t) < ε

theorem Chain.cauchy (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hs : Sampled Z φ) (hφ : StrictMono φ) : CauchyOnCompacts Z φ := by
  intro k T ε hε
  obtain ⟨m,R,hR,δ,hδ,hb⟩ := parameters k I (k*(1+moment f₀)) hε
  obtain ⟨N,hN⟩ := hz.uniform hs hφ k m T R hδ
  refine ⟨max N (k+2),fun j hj l hl t ht => ?_⟩
  have ha (n) (hn : max N (k+2) ≤ n) : 2 ≤ φ n ∧ k ≤ φ n := by
    have hu : n ≤ φ n := hφ.id_le n
    omega
  have hm (n) (hn : max N (k+2) ≤ n) := hz.member (ha n hn).1 (ha n hn).2 ht.1
  have he (n) (hn : max N (k+2) ≤ n) := hz.moment_bound h (ha n hn).1 (ha n hn).2 ht.1
  exact ((hm j hj).local_gap (hm l hl) (he j hj) (he l hl) hR hδ
    (hN j ((le_max_left _ _).trans hj) l ((le_max_left _ _).trans hl) t ht)).trans_lt hb

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
