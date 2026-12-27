import FengWangKac.BoltzmannCutoffWeakTests

/-! # From an integrated density equation to the conservative Maxwell weak formulation -/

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

theorem GaussianCurve.weak_identity (h : GaussianCurve u T c C a A)
    (hb : b.Cutoff) (hs : SolvesCutoff (full b 0) u T) (hψ : TestBound ψ K) :
    IntervalIntegrable (fun s => weakRate b (velocityLaw (u s)) ψ) volume 0 T ∧
      (∫ s in (0:ℝ)..T, weakRate b (velocityLaw (u s)) ψ) =
        meanTest (velocityLaw (u T)) ψ - meanTest (velocityLaw (u 0)) ψ := by
  let F := fun s v => ψ v * Q (full b 0) (u s) (u s) v
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod volume) :=
    h.collision_integrable (maxwell_frequency hb) hψ
  have he : (fun s => weakRate b (velocityLaw (u s)) ψ) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun s => ∫ v, F s v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
    exact weakRate_density (h.density s (Ioc_subset_Icc_self h')) hb hψ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.time,intervalIntegral.integral_of_le h.time]
  refine ⟨hi.integral_prod_left.congr he.symm,?_⟩
  have ht := h.density _ (right_mem_Icc.mpr h.time)
  have h₀ := h.density _ (left_mem_Icc.mpr h.time)
  have hj (f : Velocity → ℝ) (hf : PositiveDensity f) : Integrable (fun v => ψ v * f v) :=
    hf.integrable.bdd_mul hψ.smooth.continuous.aestronglyMeasurable ⟨K,hψ.value⟩
  unfold meanTest
  rw [integral_congr_ae he,integral_integral_swap (f := F) hi,
    velocityLaw_integral ht,velocityLaw_integral h₀,← integral_sub (hj _ ht) (hj _ h₀)]
  apply integral_congr_ae
  filter_upwards [hs] with v hv
  have hh := hv T (right_mem_Icc.mpr h.time)
  unfold F
  rw [integral_const_mul,← mul_sub,hh,add_sub_cancel_left,intervalIntegral.integral_of_le h.time]

theorem maxwell_weak_of_gaussian (hb : b.Cutoff)
    (hg : ∀ T, 0 ≤ T → GaussianCurve u T c C a A)
    (hs : ∀ T, 0 ≤ T → SolvesCutoff (full b 0) u T)
    (he : ∀ t, 0 ≤ t → HasEnergy (velocityLaw (u t)))
    (hu : ∀ t, 0 ≤ t → temperature (velocityLaw (u t)) ≤ M) :
    MaxwellWeak b (fun t => velocityLaw (u t)) M :=
  ⟨fun t ht => velocityLaw_prob ((hg t ht).density _ (right_mem_Icc.mpr ht)),he,hu,
    fun hp t ht => (hg t ht).weak_identity hb (hs t ht) hp⟩

end FengWangKac.Boltzmann
