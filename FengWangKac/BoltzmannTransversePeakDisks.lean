import FengWangKac.BoltzmannTransversePeakGrid

/-! # Embedding disjoint recoil balls into a thin transverse section -/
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
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

theorem axial (x : Velocity) (ξ : Spin) (i : Fin n) (s : ℝ) :
    ⟪(incoming (x,partner x ξ):Velocity),center s i ξ⟫_ℝ = 0 := by
  by_cases h : ξ.1 = 0
  · simp [center,h]
  have he : relative (x,partner x ξ) = spoke ξ 0 := sub_sub_cancel _ _
  have hp : speed (x,partner x ξ) ≠ 0 := by rw [speed,he,spoke_norm]; exact abs_ne_zero.mpr h
  rw [incoming_eq hp,he,spoke,center,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,LinearIsometryEquiv.inner_map_map,perpendicular]
  ring

def region (M X r : ℝ) := 8*(M*X)*r

theorem disks (hr : 0 < r) (he : 2*r ≤ π/2) (hs : s ∈ slot r i₁)
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hd : |ξ₀'.1| ≤ M*X) (x : Velocity) (i : Fin n) :
    closedBall (center s i ξ₀') (mesh M r n/2) ⊆
      strip (incoming (x,partner x ξ₀'):Velocity) (region M X r) (mesh M r n) := by
  intro z hz
  have hn := count i
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  have hm : mesh M r n ≤ r := (div_le_self (by positivity) (by linarith : 1 ≤ 8*M)).trans
    (div_le_self hr.le hn')
  have h₀ : 0 < mesh M r n := by unfold mesh; positivity
  have hs' := folded hr he hs
  rw [mem_closedBall,dist_eq_norm] at hz
  constructor
  · rw [mem_closedBall,dist_zero_right]
    have hp : tan (s/2) ≤ 4*r := (le_abs_self _).trans (hs'.half_tan.trans
      (by linarith only [Real.sin_le hs'.1.le,(inside hr hs).2]))
    have hk := norm_sub_norm_le z (center s i ξ₀')
    rw [center_norm hs'] at hk
    unfold region
    linarith only [hm,hz,hk,mul_le_mul hp hd (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM hX) hr.le,hr]
  have hh := abs_real_inner_le_norm (incoming (x,partner x ξ₀'):Velocity) (z-center s i ξ₀')
  rw [inner_sub_right,axial,sub_zero,unit_norm,one_mul] at hh
  exact hh.trans (hz.trans (by linarith))

def discs (θ : Fin n → ℝ) (M r : ℝ) (ξ : Spin) (p : Fin n × Fin n) :=
  closedBall (center (θ p.1) p.2 ξ) (mesh M r n/2)

theorem disjoint (hr : 0 < r) (he : 2*r ≤ π/2) (hθ : ∀ i, θ i ∈ slot r i)
    (hM : 1 ≤ M) (h : 1/M ≤ |ξ₀'.1|) :
    Pairwise (fun i j => Disjoint (discs θ M r ξ₀' i) (discs θ M r ξ₀' j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have ht := spacing hr he hθ hM h hij
  rw [← dist_eq_norm] at ht
  have h₁ := mem_closedBall.mp hi
  rw [dist_comm] at h₁
  exact ht.not_ge ((dist_triangle _ z _).trans ((add_le_add h₁ (mem_closedBall.mp hj)).trans_eq
    (by ring)))

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
