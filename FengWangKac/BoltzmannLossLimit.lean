import FengWangKac.BoltzmannEventLoss

/-! # Exhaustion of the full collision dissipation by invariant sectors -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def lossCap (W : Rate) (n : ℕ) (c C a A : ℝ) :=
  normalization n * pairs (fun i j : Fin n =>
    ∫ z, lossEnvelope c C a A z.1 ∂W.particleLaw i j)

theorem ProductBarriers.scaled_loss (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hp : 0 < r) (hs : Sector S R) (he : S.indicator F =ᵐ[volume] fun V => r*G V) :
    ‖r * entropyLoss W G‖ ≤ lossCap W n c C a A := by
  unfold entropyLoss dissipation lossCap
  rw [mul_left_comm, pairs_mul _ r,norm_mul,Real.norm_of_nonneg (normalization_pos hn).le]
  refine mul_le_mul_of_nonneg_left (pairs_norm fun i j hij => ?_) (normalization_pos hn).le
  rw [restricted_costPair hp hs he W hij.ne]
  refine norm_integral_le_of_norm_le ((W.bounded_particle hij.ne hw).source hf.loss_integrable) ?_
  filter_upwards [h.event_bound hf W hij.ne] with z hz
  exact (norm_indicator_le_norm_self _ _).trans hz

theorem LogSlice.pair_loss_limit (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : 0 ≤ t) (hij : i ≠ j) :
    let X := hf.datum.boundedFlow hn hw t
    let Y := fun m : ℕ => (particleForm hn hw).flow t (hf.datum.portion m n)
    let G := tensorDensity (N := n) baseThermal
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      costPair W (Y m) G i j) atTop (𝓝 (costPair W X G i j)) := by
  intro X Y G
  let J := W.particle hij
  let P := eventLoss X i j
  let E := fun m : ℕ => (Prod.fst ⁻¹' lowEnergy m n : Set (Attempt n))
  have hi : Integrable P J.law :=
    (hf.barriers hn hw ht).event_integrable hf.bounds (Lp.memLp X).1 hw hij
  have hl : Tendsto (fun m => ∫ z, (E m).indicator P z ∂J.law)
      atTop (𝓝 (∫ z, P z ∂J.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖P z‖)
      (fun m => hi.1.indicator ((lowEnergy_sector m n).measurable.preimage measurable_fst))
      hi.norm (fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _) ?_
    filter_upwards with z
    have h := tendsto_natCast_atTop_atTop.atTop_mul_const
      (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop (FengWangKac.energy z.1))]
      with m hm using (indicator_of_mem (show z ∈ E m from hm) P).symm
  unfold G
  rw [costPair_loss W hij X]
  refine hl.congr' ?_
  filter_upwards [(hf.datum.retained_one hn).eventually (lt_mem_nhds zero_lt_one)] with m hm
  exact (restricted_costPair hm (lowEnergy_sector m n)
    (hf.datum.bounded_portion hn hw ht hm) W hij).symm

theorem LogSlice.loss_limit (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      entropyLoss W ((particleForm hn hw).flow t (hf.datum.portion m n)))
        atTop (𝓝 (entropyLoss W (hf.datum.boundedFlow hn hw t))) := by
  unfold entropyLoss dissipation
  simp_rw [mul_left_comm (retained _ _) (normalization n),pairs_mul _ (retained _ _)]
  unfold pairs
  refine Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact hf.pair_loss_limit hn hw ht hij.ne
  simp only [if_neg hij]
  exact tendsto_const_nhds

end FengWangKac.Boltzmann
