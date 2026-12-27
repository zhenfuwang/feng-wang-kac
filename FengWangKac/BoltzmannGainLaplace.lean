import FengWangKac.BoltzmannGainLaw

/-! # Preservation of the full subgaussian bound under a single Maxwell gain -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}

theorem continuous_outgoing_right (p : Pair) : Continuous (outgoing p) :=
  continuous_outgoing.comp (continuous_const.prodMk continuous_id)

omit [NormedSpace ℝ E] in
theorem integrable_angle_continuous (hb : b.Cutoff) (e : Direction)
    (h : Continuous φ) (p : Pair) :
    Integrable (fun σ => φ (outgoing p σ).1) (angleLaw b e) := by
  haveI := angleLaw_prob hb e
  exact (h.comp (continuous_outgoing_right p).fst).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [SFinite μ] [SFinite ν]

theorem LaplaceBound.pair (hμ : LaplaceBound μ B) (hν : LaplaceBound ν B) (q : Pair) :
    Expected (μ.prod ν) (fun p => exp (pairDot q p)) (exp (B*Boltzmann.energy q/2)) := by
  have hl := hμ q.1
  have hr := hν q.2
  simp only [pairDot,real_inner_comm _ q.1,real_inner_comm _ q.2,Boltzmann.energy,mul_add,add_div,exp_add]
  refine ⟨hl.integrable.mul_prod hr.integrable,?_⟩
  rw [integral_prod_mul (fun v => exp ⟪v,q.1⟫_ℝ) (fun v => exp ⟪v,q.2⟫_ℝ)]
  exact mul_le_mul hl.le hr.le (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

theorem LaplaceBound.gain (hμ : LaplaceBound μ B) (hν : LaplaceBound ν B) (hb : b.Cutoff) :
    LaplaceBound (gainLaw b μ ν) B := by
  intro ξ
  have hc : Continuous (fun v : Velocity => exp ⟪v,ξ⟫_ℝ) := by fun_prop
  refine gainLaw_expected hb hc.measurable (fun _ => (exp_pos _).le)
    (fun p => integrable_angle_continuous hb _ hc p) ?_
  let e := incoming (ξ,0)
  haveI := angleLaw_prob hb e
  have hm : Measurable (Function.uncurry
      (fun p σ => exp (pairDot (outgoing (ξ,0) σ) p))) := by
    have h := continuous_outgoing_right (ξ,0)
    unfold Function.uncurry pairDot
    fun_prop
  have ht (σ : Direction) : Expected (μ.prod ν)
      (fun p => exp (pairDot (outgoing (ξ,0) σ) p)) (exp (B*‖ξ‖^2/2)) := by
    have he : Boltzmann.energy (outgoing (ξ,0) σ) = ‖ξ‖^2 := by
      rw [energy_outgoing]; simp [Boltzmann.energy]
    simpa only [he] using hμ.pair hν (outgoing (ξ,0) σ)
  rw [funext (fun p => gainTest_dual hb p ξ exp)]
  exact average_expected hm (fun _ _ => (exp_pos _).le) ht (Expected.const (angleLaw b e) _)

end FengWangKac.Boltzmann
