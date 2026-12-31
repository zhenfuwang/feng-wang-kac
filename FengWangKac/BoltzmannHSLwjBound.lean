import FengWangKac.BoltzmannHSLwjTest

/-! # Read the distributional Fisher bound out of strict shifted sublevels -/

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

/-- The information bound uses all positive shifts and strict slacks. -/
def Controlled (x : State n) (I : ℝ) :=
  ∀ a K, 0 < a → n*I < K → x ∈ sublevel n a K

variable {I : ℝ}

theorem controlled_evolution (hn : 2 ≤ n) (hb : First b) (hγ : γ ≤ 0)
    (hg : Fisher.SphereGap b Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : 0 ≤ t) (hx : Controlled x I) (he : ExchangeableDensity x) :
    Controlled (evolution hn hb.folded hγ t x) I :=
  fun a K ha hK => evolution_sublevel hn hb hγ hg hd ha ht (hx a K ha hK) he

theorem Controlled.fisher (hx : Controlled x I) (he : ExchangeableDensity x)
    (hI : 0 ≤ I) : ParticleFisherBound x (√I) := by
  intro i Y hy hk
  let D := ∫ V, particleDivergence Y i V * x V
  let B := ∫ V, ‖Y V‖^2 * x V
  have h (c : ℝ) : 2*c*D ≤ I + c^2 * B := by
    have hp : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    have hu : (n:ℝ)*(2*c*D-c^2*B) ≤ n*I := by
      have h₀ : Continuous (fun a => (n:ℝ)*dual a c Y i x) := by
        unfold dual
        fun_prop
      have ht : Tendsto (fun a => (n:ℝ)*I + a) (𝓝[>] (0:ℝ)) (𝓝 (n*I)) :=
        by
          have hv : Tendsto (fun a : ℝ => n*I + a) (𝓝[>] (0:ℝ)) (𝓝 (n*I + (0:ℝ))) :=
            tendsto_nhdsWithin_of_tendsto_nhds
              ((show Continuous (fun a : ℝ => n*I + a) by fun_prop).tendsto 0)
          simpa only [add_zero] using hv
      have hh := le_of_tendsto_of_tendsto
        (tendsto_nhdsWithin_of_tendsto_nhds (h₀.tendsto 0)) ht (by
          filter_upwards [self_mem_nhdsWithin] with a ha
          exact dual_coordinate (hx a _ ha (lt_add_of_pos_right _ ha)) he hy hk ha c i)
      simpa only [dual,zero_mul,add_zero] using hh
    exact sub_le_iff_le_add.mp ((mul_le_mul_iff_right₀ hp).mp hu)
  have hd : discrim B (-2*D) I ≤ 0 :=
    discrim_le_zero fun z => by linarith only [h z]
  rw [discrim] at hd
  rw [← sqrt_sq_eq_abs,← sqrt_mul hI]
  exact sqrt_le_sqrt (by change D^2 ≤ I*B; linarith only [hd])

end ParticleFI
end FengWangKac.Boltzmann
