import FengWangKac.BoltzmannWeakRateLimit

/-! # Stability of the time-integrated Maxwell equation under angular approximation -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem MaxwellWeak.rate_bound (h : MaxwellWeak b m M) (hb : b.Folded)
    (hψ : TestBound ψ C) (ht : 0 ≤ t) :
    ‖weakRate b (m t) ψ‖ ≤ 12*C*M*b.betaTwo := by
  haveI := h.prob t ht
  have hh : Curvature ψ C := hψ.second
  have hc := hψ.nonneg
  have hp := b.second_pos
  refine (hh.rate_bound hψ.smooth hb (h.energy _ ht)).trans ?_
  gcongr
  exact h.bound _ ht

theorem weak_time_limit {X : ℝ → ℝ → Measure Velocity}
    (hb : b.Folded) (hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), MaxwellWeak (angleCut b ε) (X ε) M)
    (hψ : TestBound ψ C)
    (hv : ∀ s, 0 ≤ s → Tendsto (fun ε => meanTest (X ε s) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (meanTest (m s) ψ)))
    (hd : ∀ s, 0 ≤ s → Tendsto (fun ε => weakRate (angleCut b ε) (X ε s) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (weakRate b (m s) ψ))) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => weakRate b (m s) ψ) volume 0 t ∧
      (∫ s in (0:ℝ)..t, weakRate b (m s) ψ) = meanTest (m t) ψ - meanTest (m 0) ψ := by
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.eventually hs)
  let r := fun n => p (n+k)
  have hr : Tendsto r atTop (𝓝[>] (0:ℝ)) := hp.comp (tendsto_add_atTop_nat k)
  have hw (n : ℕ) : MaxwellWeak (angleCut b (r n)) (X (r n)) M :=
    hk _ (Nat.le_add_left k n)
  let R := fun n s => weakRate (angleCut b (r n)) (X (r n) s) ψ
  let ν := volume.restrict (Ioc (0:ℝ) t)
  have hm (n : ℕ) : AEStronglyMeasurable (R n) ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((hw n).equation hψ t ht).1).aestronglyMeasurable
  have hi : Integrable (fun _ => 12*C*M*b.betaTwo) ν := integrableOn_const (by simp)
  have hl : ∀ᵐ s ∂ν, Tendsto (fun n => R n s) atTop (𝓝 (weakRate b (m s) ψ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s h
    exact (hd s h.1.le).comp hr
  have hu (s : ℝ) (h : 0 ≤ s) (n : ℕ) : ‖R n s‖ ≤ 12*C*M*b.betaTwo := by
    have hM := (temperature_nonneg _).trans ((hw n).bound s h)
    have hc := hψ.nonneg
    refine ((hw n).rate_bound (angleCut_folded hb _) hψ h).trans ?_
    exact mul_le_mul_of_nonneg_left (Angular.beta_mono (angleCut_le b _)) (by positivity)
  have hd' (n : ℕ) : ∀ᵐ s ∂ν, ‖R n s‖ ≤ 12*C*M*b.betaTwo := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s h
    exact hu s h.1.le n
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,?_⟩
  · filter_upwards [hl,ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s h h'
    exact le_of_tendsto' h.norm (hu s h'.1.le)
  refine tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) (Eventually.of_forall hd') hi hl)
    ((((hv t ht).sub (hv 0 le_rfl)).comp hr).congr' (Eventually.of_forall fun n => ?_))
  exact ((hw n).equation hψ t ht).2.symm.trans (intervalIntegral.integral_of_le ht)

end FengWangKac.Boltzmann
