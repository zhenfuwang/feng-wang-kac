import FengWangKac.BoltzmannFocusChoice

/-! # Two independent radii for the velocity test and the spatial localization -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

open CapMass

def maximum (n : ℕ) (a r : ℝ) (y : Velocity) (f : Velocity → ℝ) :=
  sSup (range (focused n a r y f))

theorem Peak.eq (hx : Peak n a r y f x) :
    maximum n a r y f = focused n a r y f x :=
  (show IsGreatest (range (focused n a r y f)) (focused n a r y f x) from
    ⟨mem_range_self _,by rintro _ ⟨z,rfl⟩; exact hx z⟩).csSup_eq

theorem focused_le (hf : Density f) (ha : 0 < a) (n : ℕ) (r : ℝ) (x y : Velocity) :
    focused n a r y f x ≤ sample (CapMass.cap r) f x :=
  mul_le_of_le_one_left (CapMass.cap_nonneg hf _ _) (shade_le ha _ _ _)

theorem peak_exists (hf : Density f) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    ∃ x, Peak n a r y f x := by
  let F := focused n a r y f
  have hc : Continuous F := by
    have hi : Continuous fun z => square a (z-y) := by unfold square; fun_prop
    exact ((continuous_const.div hi (fun z => (square_pos ha _).ne')).pow n).mul
      ((probe_cap hr).sample_cont hf)
  by_cases h : ∃ z, 0 < F z
  · obtain ⟨z,hz⟩ := h
    let D := max ‖z-y‖ (a/F z)
    have hz' : z ∈ closedBall y D := by
      rw [mem_closedBall,dist_eq_norm]
      exact le_max_left _ _
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall y D).exists_isMaxOn ⟨z,hz'⟩ hc.continuousOn
    refine ⟨x,fun v => ?_⟩
    by_cases hv : ‖v-y‖ ≤ D
    · exact hx (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    have h₁ := (div_le_iff₀ hz).mp ((le_max_right ‖z-y‖ (a/F z)).trans (le_of_not_ge hv))
    have hv' : 0 < ‖v-y‖ := lt_of_le_of_lt
      ((norm_nonneg _).trans (le_max_left _ _)) (lt_of_not_ge hv)
    refine le_trans (mul_le_of_le_one_right (shade_pos ha _ _ _).le
      ((le_abs_self _).trans (sample_unit hf (probe_cap hr) v))) (le_trans ?_ (hx hz'))
    exact le_of_mul_le_mul_right ((shade_decay ha hn v y).trans (h₁.trans_eq (mul_comm _ _))) hv'
  push_neg at h
  exact ⟨0,fun z => (h z).trans (mul_nonneg (shade_pos ha _ _ _).le
    (CapMass.cap_nonneg hf _ _))⟩

theorem below (hf : Density f) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (x y : Velocity) :
    focused n a r y f x ≤ maximum n a r y f := by
  obtain ⟨z,hz⟩ := peak_exists hf ha hr hn y
  exact (hz x).trans_eq hz.eq.symm

theorem centered (hf : Density f) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    sample (CapMass.cap r) f y ≤ maximum n a r y f := by
  simpa only [focused,shade_self ha,one_mul] using below hf ha hr hn y y

theorem remote_bound (hf : Density f) (ha : 0 < a) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity)
    (hh : ∀ z, sample (CapMass.cap r) f z ≤ U) :
    maximum n a r y f ≤ U := by
  obtain ⟨x,hx⟩ := peak_exists hf ha hr hn y
  rw [hx.eq]
  exact (focused_le hf ha n r x y).trans (hh x)

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
