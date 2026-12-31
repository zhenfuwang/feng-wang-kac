import FengWangKac.BoltzmannHSLwpCauchy

/-! # Sequential compactness in marginal total variation, uniformly on bounded time intervals -/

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

abbrev Space (n : ℕ) := Lp ℝ 1 (volume : Measure (Configuration n))

def embed (F : Configuration n → ℝ) : Space n := by
  classical
  exact if h : Integrable F then h.toL1 F else 0

theorem embed_ae (h : Integrable F) : ⇑(embed F) =ᵐ[volume] F := by
  classical
  rw [embed,dif_pos h]
  exact h.coeFn_toL1

theorem dist_embed (hf : Integrable F) (hg : Integrable G) :
    dist (embed F) (embed G) = variation F G := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (embed F) (embed G),embed_ae hf,embed_ae hg]
    with V h hh hk
  rw [h,Pi.sub_apply,hh,hk,Real.norm_eq_abs]

theorem large (hφ : StrictMono φ) (k : ℕ) :
    ∀ᶠ j in atTop, 2 ≤ φ j ∧ k+1 ≤ φ j := by
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (k+2))] with j hj
  change k+2 ≤ φ j at hj
  omega

structure Limit (Z : ∀ n, ℝ → State n) (φ : ℕ → ℕ)
    (U : ∀ k, ℝ → Configuration k → ℝ) : Prop where
  strict : StrictMono φ
  integrable : ∀ k t, 0 ≤ t → Integrable (U k t)
  uniform : ∀ k T ε, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T,
    variation (block Z k (φ j) t) (U k t) < ε

theorem Limit.point (h : Limit Z φ U) (k : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun j => variation (block Z k (φ j) t) (U k t)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.uniform k t ε hε] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ variation _ _ from
    integral_nonneg fun _ => abs_nonneg _)]
  exact hj _ (right_mem_Icc.mpr ht)

theorem Chain.converges (hz : Chain b γ f₀ I Z) (hφ : StrictMono φ)
    (hc : CauchyOnCompacts Z φ) : ∃ U, Limit Z φ U := by
  let f (k : ℕ) (t : ℝ) (j : ℕ) := embed (block Z k (φ j) t)
  let g (k : ℕ) (t : ℝ) := limUnder atTop (f k t)
  have ht (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : Tendsto (f k t) atTop (𝓝 (g k t)) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hc k t ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (large hφ k)
    refine ⟨max N M,fun j hj l hl => ?_⟩
    have hi (n) (hn : max N M ≤ n) : Integrable (block Z k (φ n) t) := by
      obtain ⟨h₁,h₂⟩ := hM n ((le_max_right _ _).trans hn)
      exact (hz.member h₁ (Nat.le_of_succ_le h₂) ht).integrable
    exact (dist_embed (hi j hj) (hi l hl)).trans_lt
      (hN j ((le_max_left _ _).trans hj) l ((le_max_left _ _).trans hl) t (right_mem_Icc.mpr ht))
  refine ⟨fun k t => ⇑(g k t),⟨hφ,fun k t _ => L1.integrable_coeFn _,?_⟩⟩
  intro k T ε hε
  obtain ⟨N,hN⟩ := hc k T (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N,large hφ k] with j hj hg t ht'
  have hi := (hz.member hg.1 (Nat.le_of_succ_le hg.2) ht'.1).integrable
  rw [← dist_embed hi (L1.integrable_coeFn _)]
  have he : embed (⇑(g k t)) = g k t := by
    exact Lp.ext (embed_ae (L1.integrable_coeFn _))
  rw [he]
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (ht _ _ ht'.1)) ?_)
    (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N,large hφ k] with l hl hg'
  have hi' := (hz.member hg'.1 (Nat.le_of_succ_le hg'.2) ht'.1).integrable
  exact (dist_embed hi hi').trans_le (hN j hj l hl t ht').le

/-- Every subsequence has a further subsequence along which all marginal paths
converge strongly in L¹, uniformly on each bounded nonnegative time interval. -/
theorem Chain.compact (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hψ : StrictMono ψ) : ∃ φ, StrictMono φ ∧ ∃ U, Limit Z (ψ ∘ φ) U := by
  obtain ⟨φ,hφ,hs⟩ := hz.subsequence ψ
  exact ⟨φ,hφ,hz.converges (hψ.comp hφ) (hz.cauchy h hs (hψ.comp hφ))⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
