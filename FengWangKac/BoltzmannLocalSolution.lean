import FengWangKac.BoltzmannSectorEvolution

/-! # The full master equation tested on bounded energy sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

theorem master_L2_integrable (hb : W.pair.Bounded L) (hf : MemLp F 2) (hg : MemLp G 2) :
    Integrable (fun V => F V * master W G V) := by
  have hi (i j : Fin n) (h : i < j) : Integrable (fun V => F V * step W i j G V) := by
    rw [step_eq W h.ne]
    exact (Rate.bounded_particle h.ne hb).integrable_test hg hf
  apply ((integrable_pairs (H := fun i j V => F V * step W i j G V) hi).const_mul
    ((n:ℝ)-1)⁻¹).congr
  filter_upwards with V
  rw [master,mul_left_comm (F V)]
  simp only [pairs,Finset.mul_sum,mul_ite,mul_zero]

theorem master_cap (W : Rate) (K : ℝ) (G : Configuration n → ℝ) :
    master W ((lowEnergy K n).indicator G) =
      (lowEnergy K n).indicator (master (W.below (pairCap K n)) G) := by
  rw [← master_restrict,master_stable W le_rfl,master_restrict]

theorem LocalFrequency.integrable (h : LocalFrequency W B) (K : ℝ) (x : State n)
    (hg : MemLp G 2) :
    Integrable (fun V => x V * master W ((lowEnergy K n).indicator G) V) := by
  have hi := master_L2_integrable (h (pairCap K n)) (Lp.memLp x)
    (hg.indicator (lowEnergy_sector K n).measurable)
  rwa [master_stable W le_rfl,← master_restrict] at hi

/-- The derivative is tested against every square-integrable function
restricted to an invariant sublevel. At zero it is a right derivative. -/
structure LocalSolution (W : Rate) (f : Velocity → ℝ) (C a : ℝ) (X : ℝ → State n) : Prop where
  initial : ⇑(X 0) =ᵐ[volume] tensorDensity f
  law : ∀ r, 0 ≤ r → ParticleLaw f C a (X r)
  derivative : ∀ (K : ℝ) (G : Configuration n → ℝ), MemLp G 2 → ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun r => ∫ V, (lowEnergy K n).indicator G V * X r V)
      (∫ V, X t V * master W ((lowEnergy K n).indicator G) V) (Ici 0) t

theorem LocalFrequency.solution (h : LocalFrequency W B) (hn : 2 ≤ n)
    (hf : GaussianDatum f C a) :
    LocalSolution W f C a (fun t => h.flow hn t (hf.initial n)) := by
  refine ⟨by rw [h.zero]; exact hf.initial_ae n,fun _ ht => h.law hn ht hf,?_⟩
  intro K G hg t ht
  let x := hf.initial n
  let Z := fun s => h.flow hn s x
  let Y := fun s => (h.form hn (pairCap K n)).flow s (restrictEnergy K x)
  have he (s : ℝ) (hs : 0 ≤ s) : ⇑(Y s) =ᵐ[volume] (lowEnergy K n).indicator (Z s) := by
    unfold Y
    rw [← h.restrict_flow hn hs]
    exact restrictEnergy_ae _ _
  have hi (s : ℝ) (hs : 0 ≤ s) :
      (∫ V, (lowEnergy K n).indicator G V * Z s V) = ∫ V, G V * Y s V := by
    apply integral_congr_ae
    filter_upwards [he s hs] with V hv
    rw [hv]
    by_cases hV : V ∈ lowEnergy K n <;> simp [hV]
  have hd : (∫ V, Z t V * master W ((lowEnergy K n).indicator G) V) =
      ∫ V, Y t V * master (W.below (pairCap K n)) G V := by
    rw [master_cap]
    apply integral_congr_ae
    filter_upwards [he t ht] with V hv
    rw [hv]
    by_cases hV : V ∈ lowEnergy K n <;> simp [hV]
  change HasDerivWithinAt _ (∫ V, Z t V * master W ((lowEnergy K n).indicator G) V) _ _
  rw [hd]
  exact (master_derivative hn (h (pairCap K n)) (restrictEnergy K x) hg t).hasDerivWithinAt.congr
    hi (hi t ht)

end FengWangKac.Boltzmann
