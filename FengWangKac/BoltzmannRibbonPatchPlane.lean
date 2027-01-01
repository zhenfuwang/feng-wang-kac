import FengWangKac.BoltzmannRibbonPatchLanding

/-! # Quadratic normal displacement and planar localization of the incoming cap -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

/-- The translated cap is confined in the normal direction to a slab of
half-width twice its radius, uniformly in the tangential displacement. -/
def plate (x : Velocity) (e : Direction) (J r : ℝ) :=
  closedBall x (2*J*r) ∩ LocalMass.slab x e (2*r)

theorem plate_meas (x : Velocity) (e : Direction) (J r : ℝ) :
    MeasurableSet (plate x e J r) :=
  measurableSet_closedBall.inter (slab_meas _ _ _)

theorem inside (x : Velocity) (e : Direction) (hj : 1 ≤ J) (hr : 0 < r) :
    closedBall x r ⊆ plate x e J r := by
  intro v hv
  refine ⟨closedBall_subset_closedBall (by nlinarith : r ≤ 2*J*r) hv,?_⟩
  rw [mem_closedBall,dist_eq_norm] at hv
  exact (abs_real_inner_le_norm (e:Velocity) (v-x)).trans (by rw [unit_norm]; linarith)

theorem normal (p : Pair) (σ : Direction) :
    Boltzmann.speed p*|⟪(incoming p:Velocity),Boltzmann.shift p σ⟫_ℝ| =
      ‖Boltzmann.shift p σ‖^2 := by
  have h : ⟪(incoming p:Velocity),Boltzmann.shift p σ⟫_ℝ =
      Boltzmann.speed p/2*(dot (incoming p) σ-1) := by
    rw [Boltzmann.shift,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
      unit_norm,one_pow]
    rfl
  rw [h,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (speed_nonneg _) two_pos.le) (sub_nonpos.mpr (dot_le _ _))),shift_square]
  ring

theorem plate_landing (hd : 0 < ‖x-w‖) (hj : 1 ≤ J) (hr : 0 < r)
    (hd' : J^2*r ≤ ‖x-w‖)
    (h : σ ∈ landing (J*r/‖x-w‖) r x w v) :
    v ∈ plate x (incoming (x,w)) J r := by
  have h₁ : ‖Boltzmann.shift (x,w) σ‖ ≤ J*r := by
    refine (bend_shift (x,w) σ).trans ?_
    have hi := mul_le_mul_of_nonneg_left h.1.2 hd.le
    rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_div_cancel₀ _ hd.ne'] at hi
    change ‖x-w‖/2*bend (incoming (x,w)) σ ≤ J*r
    linarith only [hi]
  let e := incoming (x,w)
  let z := Boltzmann.shift (x,w) σ
  have h₂ : |⟪(e:Velocity),z⟫_ℝ| ≤ r := by
    apply le_of_mul_le_mul_left _ hd
    change Boltzmann.speed (x,w) * |⟪(incoming (x,w):Velocity),Boltzmann.shift (x,w) σ⟫_ℝ| ≤ _
    rw [normal]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    rw [mul_pow,pow_two r,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd' hr.le
  have h₃ := abs_real_inner_le_norm (e:Velocity) (v-(x-z))
  rw [unit_norm,one_mul] at h₃
  have h₄ : |⟪(e:Velocity),v-(x-z)⟫_ℝ| ≤ r := h₃.trans h.2
  refine ⟨localize hd hj hr h,?_⟩
  change |⟪(e:Velocity),v-x⟫_ℝ| ≤ 2*r
  rw [show v-x = (v-(x-z))-z by abel,inner_sub_right,two_mul]
  exact (abs_sub _ _).trans (add_le_add h₄ h₂)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
