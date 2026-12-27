import FengWangKac.BoltzmannReference

/-! # Differentiating the restricted logarithm of the product reference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

namespace ReferenceAt

theorem tensor_derivative (h : ReferenceAt u A t R C) (hs : Sector S R) :
    ∀ᵐ V ∂volume, HasDerivAt (fun s => localLog S (tensorDensity (u s)) V)
      (localSum S A V) t := by
  filter_upwards [ae_all_labels (n := n) h.derivative] with V hv
  by_cases hm : V ∈ S
  · rw [localSum,indicator_of_mem hm]
    have he : HasDerivAt (fun s => ∑ i, log (u s (V i))) (∑ i, A (V i)) t :=
      HasDerivAt.fun_sum fun i _ => hv i (hs.bounded V hm i)
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [h.density] with s hf
    rw [localLog,indicator_of_mem hm,log_tensor hf]
  simp only [localLog,localSum,indicator_of_notMem hm]
  exact hasDerivAt_const _ _

theorem tensor_slopes (h : ReferenceAt u A t R C) (hs : Sector S R) :
    ∀ᶠ s in 𝓝[≠] t, ∀ᵐ V ∂volume,
      |slope (fun r => localLog S (tensorDensity (u r)) V) t s| ≤
        S.indicator (fun _ => n*C) V := by
  filter_upwards [h.slope_bound,h.density.filter_mono nhdsWithin_le_nhds] with s hh hf
  filter_upwards [ae_all_labels (n := n) hh] with V hv
  by_cases hm : V ∈ S
  · have hu := label_bound (A := fun v => slope (fun r => log (u r v)) t s) V
      (fun i => hv i (hs.bounded V hm i))
    simp only [localLog,indicator_of_mem hm,slope_def_module,log_tensor hf,
      log_tensor h.density.self_of_nhds,← Finset.sum_sub_distrib,← Finset.smul_sum] at hu ⊢
    exact hu
  simp [localLog,hm,slope_def_module]

theorem log_curve (h : ReferenceAt u A t R C) (hs : Sector S R) :
    ∃ (Y : ℝ → State n) (y : State n), HasDerivAt Y y t ∧
      (∀ᶠ s in 𝓝 t, ⇑(Y s) =ᵐ[volume] localLog S (tensorDensity (u s))) ∧
      ⇑y =ᵐ[volume] localSum S A := by
  classical
  let Φ := fun s => localLog S (tensorDensity (u s))
  let Y : ℝ → State n := fun s => if hm : MemLp (Φ s) 2 then hm.toLp _ else 0
  have he : ∀ᶠ s in 𝓝 t, ⇑(Y s) =ᵐ[volume] Φ s := by
    filter_upwards [h.density,h.logarithm] with s hf hh
    have hm : MemLp (Φ s) 2 := localLog_L2 hs hf hh
    simp only [Y,dif_pos hm]
    exact hm.coeFn_toLp
  have hm := localSum_L2 hs h.measurable h.bound
  exact ⟨Y,hm.toLp _,derivative_L2 he hm.coeFn_toLp (h.tensor_derivative hs)
    (h.tensor_slopes hs) (memLp_indicator_const 2 hs.measurable (n*C) (Or.inr hs.finite)),
    he,hm.coeFn_toLp⟩

end ReferenceAt
end FengWangKac.Boltzmann
