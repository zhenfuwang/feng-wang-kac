import FengWangKac.BoltzmannTransverseMassSweep

/-! # Volume bounds for orthogonal strips inside a ball -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def strip (v : Velocity) (R a : ℝ) :=
  closedBall (0:Velocity) R ∩ {z : Velocity | |⟪v,z⟫_ℝ| ≤ a}

theorem strip_meas (v : Velocity) (R a : ℝ) : MeasurableSet (strip v R a) :=
  measurableSet_closedBall.inter (measurableSet_le (by fun_prop) measurable_const)

theorem shift (hv : ‖v‖ = 1) (hz : z ∈ closedBall (0:Velocity) R)
    (ht : t ∈ Icc (0:ℝ) R) : z-t • v ∈ closedBall (0:Velocity) (2*R) := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,hv,Real.norm_of_nonneg ht.1]
  linarith [ht.2]

def stripCost := π*4/3*16

theorem strip_pos : 0 < stripCost := by unfold stripCost; positivity

theorem single (hv : ‖v‖ = 1) (ha : 0 < a) (hR : 0 < R) :
    volume.real (strip v R a) ≤ stripCost * R^2 * a := by
  refine (sweep (strip_meas v R a) measurableSet_closedBall
    (measure_closedBall_lt_top (x := (0:Velocity)) (r := 2*R)).ne hv ha hR
    (fun _ h => h.2) (fun _ h _ ht => shift hv h.1 ht)).trans_eq ?_
  rw [volume_velocity_ball 0 (by positivity)]
  unfold stripCost
  field_simp
  ring

theorem double (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hp : ⟪w,v⟫_ℝ = 0)
    (ha : 0 < a) (hb : 0 < B) (hR : 0 < R) :
    volume.real (strip v R a ∩ strip w R B) ≤ 8*stripCost * R * a * B := by
  have h₁ : ∀ z ∈ strip v R a ∩ strip w R B, ∀ t ∈ Icc (0:ℝ) R,
      z-t • v ∈ strip w (2*R) B := by
    intro z hz t ht
    refine ⟨shift hv hz.1.1 ht,?_⟩
    change |⟪w,z-t • v⟫_ℝ| ≤ B
    rw [inner_sub_right,real_inner_smul_right,hp,mul_zero,sub_zero]
    exact hz.2.2
  have h₂ := sweep ((strip_meas v R a).inter (strip_meas w R B)) (strip_meas w (2*R) B)
    (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
    hv ha hR (fun _ h => h.1.2) h₁
  refine h₂.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (single hw hb (show 0 < 2*R by positivity)) (by positivity))
    hR.le).trans_eq ?_)
  field_simp
  ring

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
