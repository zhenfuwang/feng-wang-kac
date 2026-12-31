import FengWangKac.BoltzmannHSLwkCompact
import FengWangKac.BoltzmannSymmetry

/-! # Contraction of the physical Fisher bound for exchangeable particle laws -/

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

variable {I : ℝ}

theorem mollify_limit (hf : MemLp F 2 volume) :
    Tendsto (fun m => (particleMollify_memLp hf m).toLp _) atTop (𝓝 (hf.toLp F)) := by
  have ht := particleMollify_tendsto_L2 hf
  have hu (m : ℕ) : ‖(particleMollify_memLp hf m).toLp _ - hf.toLp F‖^2 =
      ∫ V, ‖particleMollify m F V - F V‖^2 := by
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((particleMollify_memLp hf m).toLp _) (hf.toLp F),
      (particleMollify_memLp hf m).coeFn_toLp,hf.coeFn_toLp] with V h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂,Real.norm_eq_abs,sq_abs]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← hu] at ht
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

theorem controlled_of_bound (hi : Integrable x) (hn : ∀ᵐ V ∂volume, 0 ≤ x V)
    (hf : ParticleFisherBound x (√I)) (hI : 0 ≤ I) : Controlled x I := by
  intro a K ha hK
  have ht := mollify_limit (Lp.memLp x)
  rw [Lp.toLp_coeFn] at ht
  apply isClosed_closure.mem_of_tendsto ht
  exact Eventually.of_forall fun m =>
    (mollify_majorized hi hn (Lp.memLp x) hf hI m).controlled a K ha hK

theorem controlled_iff (hi : Integrable x) (hn : ∀ᵐ V ∂volume, 0 ≤ x V)
    (he : ExchangeableDensity x) (hI : 0 ≤ I) :
    Controlled x I ↔ ParticleFisherBound x (√I) :=
  ⟨fun h => h.fisher he hI,fun h => controlled_of_bound hi hn h hI⟩

/-- The full, unregularized Kac flow preserves every per-label distributional Fisher
bound. No smoothness, tail condition or strict positivity is required of the input. -/
theorem invariant (hn : 2 ≤ n) (hb : First b) (hγ : γ ≤ 0)
    (hg : Fisher.SphereGap b Λ) (hd : γ^2 ≤ 4*Λ)
    (hi : Integrable x) (hp : ∀ᵐ V ∂volume, 0 ≤ x V) (he : ExchangeableDensity x)
    (hI : 0 ≤ I) (hf : ParticleFisherBound x I) (ht : 0 ≤ t) :
    ParticleFisherBound (evolution hn hb.folded hγ t x) I := by
  have hc := controlled_of_bound (I := I^2) hi hp (by rwa [Real.sqrt_sq hI]) (sq_nonneg _)
  have h := controlled_evolution hn hb hγ hg hd ht hc he
  simpa only [Real.sqrt_sq hI] using
    h.fisher (evolution_exchangeable hn hb.folded hγ ht he) (sq_nonneg _)

end ParticleFI
end FengWangKac.Boltzmann
