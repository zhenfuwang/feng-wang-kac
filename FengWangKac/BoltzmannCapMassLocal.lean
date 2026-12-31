import FengWangKac.BoltzmannCapMassDyadic

/-! # Separation of the local collision integral at a maximizing center -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def localPairs (x : Velocity) (L r : ℝ) := {p : Pair | ‖x-p.2‖ ≤ L*r}
def fast (x : Velocity) (L r : ℝ) := localPairs x L r \ slow (r/4)

theorem local_meas (x : Velocity) (L r : ℝ) : MeasurableSet (localPairs x L r) :=
  measurableSet_le (by fun_prop) measurable_const

theorem fast_meas (x : Velocity) (L r : ℝ) : MeasurableSet (fast x L r) :=
  (local_meas _ _ _).diff (slow_meas _)

theorem slow_support (hr : 0 < r) (hL : 4 ≤ L) (hs : p ∈ slow (r/4))
    (hw : p ∉ localPairs x L r) (f : Velocity → ℝ) (b : Angular) (γ : ℝ) :
    tested b γ (cap r) f x p = 0 := by
  have h₁ : 4*r < ‖x-p.2‖ := (mul_le_mul_of_nonneg_right hL hr.le).trans_lt (lt_of_not_ge hw)
  have h₂ : speed p ≤ r/4 := hs
  have h₃ : ‖x-p.2‖ ≤ ‖p.1-x‖ + speed p := by
    rw [norm_sub_rev p.1 x]
    exact norm_sub_le_norm_sub_add_norm_sub x p.1 p.2
  have h₄ := cap_zero hr (show r ≤ ‖p.1-x‖ by linarith)
  have h₅ (σ : Direction) : cap r ((outgoing p σ).1-x) = 0 := by
    apply cap_zero hr
    have h := norm_sub_le_norm_sub_add_norm_sub p.1 (outgoing p σ).1 x
    rw [show p.1-(outgoing p σ).1 = -shift p σ by rw [outgoing_shift]; simp,norm_neg] at h
    linarith only [h,h₁,h₂,h₃,hr,shift_le_speed p σ]
  simp [tested,effect,LocalMass.action,LocalMass.swing,move,LocalMass.gain,h₅,h₄]

theorem local_split (hi : Integrable (test f x r) (full b γ).law)
    (hr : 0 < r) (hL : 4 ≤ L) :
    drift b γ f x r (localPairs x L r) =
      drift b γ f x r (slow (r/4)) + drift b γ f x r (fast x L r) := by
  rw [← drift_add hi (fast_meas _ _ _) (disjoint_left.mpr (fun _ hs hf => hf.2 hs))]
  rw [drift,drift,← integral_indicator (local_meas _ _ _),
    ← integral_indicator ((slow_meas _).union (fast_meas _ _ _))]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ localPairs x L r
  · have hu : p ∈ slow (r/4) ∪ fast x L r :=
      (em (p ∈ slow (r/4))).imp id fun hx => ⟨h,hx⟩
    rw [indicator_of_mem h,indicator_of_mem hu]
  rw [indicator_of_notMem h]
  by_cases hs : p ∈ slow (r/4)
  · rw [indicator_of_mem (mem_union_left _ hs),slow_support hr hL hs h]
  rw [indicator_of_notMem (show p ∉ slow (r/4) ∪ fast x L r from
    fun h' => h'.elim hs (fun h' => h h'.1))]

theorem fast_bound (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ)
    (hr : 0 < r) (hL : 4 ≤ L) :
    |drift b γ f x r (fast x L r)| ≤
      ((r/4)^(γ+1)/r * G)*(∫ v in closedBall x (16*L*r), f v)^2 := by
  refine box_bound hi hf hb hγ hr (by positivity) (fast_meas _ _ _) measurableSet_closedBall ?_
  intro p hp hne
  have h : p.2 ∈ closedBall x (L*r) := by
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact hp.1
  refine ⟨(lt_of_not_ge hp.2).le,?_,closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (by linarith : L ≤ 16*L) hr.le) h⟩
  exact of_not_not fun hh => hne (tested_support hb.folded (probe_cap hr)
    (by linarith : 1 ≤ L) γ h hh)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
