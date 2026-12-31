import FengWangKac.BoltzmannHSUxTensor
import FengWangKac.BoltzmannCutoffWeak

/-! # Pairing particle L¹ densities with bounded observables evolving in L² -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {z z' : State n} {Y Y' : L1States n}
variable {ι : Type*} {ℓ : Filter ι} {ζ : ι → State n} {ξ : ι → L1States n}

def Subunit (z : State n) := ∀ᵐ V ∂volume, z V ∈ Icc (0:ℝ) 1

def pairingL1 (z : State n) (Y : L1States n) := ∫ V, Y V * z V

theorem Subunit.bound (hz : Subunit z) : ∀ᵐ V ∂volume, ‖z V‖ ≤ 1 :=
  hz.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2

theorem Subunit.paired (hz : Subunit z) (hF : Integrable F) :
    Integrable (fun V => F V * z V) := by
  simp only [mul_comm (F _)]
  exact hF.bdd_mul' (Lp.aestronglyMeasurable _) hz.bound

theorem Subunit.contract (hz : Subunit z) (hF : Integrable F) (hG : Integrable G) :
    dist (∫ V, F V * z V) (∫ V, G V * z V) ≤ ∫ V, ‖F V - G V‖ := by
  rw [dist_eq_norm,← integral_sub (hz.paired hF) (hz.paired hG)]
  refine norm_integral_le_of_norm_le (hF.sub hG).norm ?_
  filter_upwards [hz.bound] with V hv
  rw [← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

theorem Subunit.distance (hz : Subunit z) (Y Y' : L1States n) :
    dist (pairingL1 z Y) (pairingL1 z Y') ≤ dist Y Y' := by
  refine (hz.contract (L1.integrable_coeFn Y) (L1.integrable_coeFn Y')).trans_eq ?_
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub Y Y').mono fun V hv => congrArg norm hv.symm)

theorem Subunit.slope (hz : Subunit z) (Y Y' : L1States n) (c : ℝ) :
    pairingL1 z (c • (Y - Y')) = c * (pairingL1 z Y - pairingL1 z Y') := by
  unfold pairingL1
  rw [← integral_sub (hz.paired (L1.integrable_coeFn Y)) (hz.paired (L1.integrable_coeFn Y')),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (Y - Y'),Lp.coeFn_sub Y Y'] with V ha hb
  rw [ha,Pi.smul_apply,hb,Pi.sub_apply,smul_eq_mul,mul_assoc,sub_mul]

theorem test_approx (Y : L1States n) (hε : 0 < ε) :
    ∃ F : Configuration n → ℝ, Integrable F ∧ MemLp F 2 ∧ (∫ V, ‖Y V - F V‖) < ε := by
  let F := fun (k : ℕ) (V : Configuration n) => if ‖Y V‖ ≤ k then Y V else 0
  have hy := L1.integrable_coeFn Y
  have hm (k) : Measurable (F k) := Measurable.ite (measurableSet_le
    (Lp.stronglyMeasurable Y).measurable.norm measurable_const)
    (Lp.stronglyMeasurable Y).measurable measurable_const
  have hh : Tendsto (fun k => ∫ V, ‖Y V - F k V‖) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (α := Configuration n) (μ := volume) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (hy.aestronglyMeasurable.sub (hm k).aestronglyMeasurable).norm)
      hy.norm (fun k => ae_of_all _ fun V => ?_) (ae_of_all _ fun V => ?_)
    · simp only [F]
      split <;> simp
    obtain ⟨j,hj⟩ := exists_nat_ge ‖Y V‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    simp only [F,if_pos (hj.trans (Nat.cast_le.mpr hk)),sub_self,norm_zero]
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  refine ⟨F k,hy.norm.mono' (hm k).aestronglyMeasurable ?_,
    (memLp_two_iff_integrable_sq (hm k).aestronglyMeasurable).mpr ?_,hk⟩
  · exact ae_of_all _ fun V => by unfold F; split <;> simp
  refine (hy.norm.const_mul (k:ℝ)).mono' ((hm k).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun V => ?_)
  rw [norm_pow,sq]
  unfold F
  split
  · next h => exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  simp
  positivity

theorem pairing_tendsto (hζ : Tendsto ζ ℓ (𝓝 z)) (hξ : Tendsto ξ ℓ (𝓝 Y))
    (hb : ∀ᶠ i in ℓ, Subunit (ζ i)) (hz : Subunit z) :
    Tendsto (fun i => pairingL1 (ζ i) (ξ i)) ℓ (𝓝 (pairingL1 z Y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨F,hi,hm,hf⟩ := test_approx Y he
  have ht := hζ.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hm.toLp F))
  simp only [test_eq _ hm] at ht
  filter_upwards [hb,(Metric.tendsto_nhds.mp ht _ he),
    (Metric.tendsto_nhds.mp hξ _ he)] with i hx hu hv
  have h₁ := (hx.distance (ξ i) Y).trans_lt hv
  have h₂ := (hx.contract (L1.integrable_coeFn Y) hi).trans_lt hf
  have h₃ := (hz.contract (L1.integrable_coeFn Y) hi).trans_lt hf
  have h₄ := dist_triangle (pairingL1 (ζ i) (ξ i)) (pairingL1 (ζ i) Y) (pairingL1 z Y)
  have h₅ := dist_triangle (pairingL1 (ζ i) Y) (∫ V, F V * ζ i V) (pairingL1 z Y)
  have h₆ := dist_triangle (∫ V, F V * ζ i V) (∫ V, F V * z V) (pairingL1 z Y)
  rw [dist_comm] at h₃
  unfold pairingL1 at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hu]

theorem pairing_derivative {X : ℝ → State n} {Y : ℝ → L1States n} {D : L1States n}
    (hx : ContinuousAt X t) (hy : HasDerivAt Y D t) (hb : ∀ᶠ s in 𝓝 t, Subunit (X s))
    (hf : HasDerivAt (fun s => pairingL1 (X s) (Y t)) R t) :
    HasDerivAt (fun s => pairingL1 (X s) (Y s)) (pairingL1 (X t) D + R) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hf ⊢
  have he := hb.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  refine ((pairing_tendsto (hx.tendsto.mono_left nhdsWithin_le_nhds) hy he
    hb.self_of_nhds).add hf).congr' ?_
  filter_upwards [he] with s hs
  rw [slope_def_module,slope_def_module,slope_def_module,hs.slope,smul_eq_mul,smul_eq_mul]
  ring

end FengWangKac.Boltzmann.Continuation.Fluctuation
