import FengWangKac.BoltzmannTransversePeakCompass

/-! # Separated samples of the collision recoil on each frame -/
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

def center (s : ℝ) (i : Fin n) (ξ : Spin) :=
  tan (s/2) • (ξ.1 • frameMap ξ.2 (tangent i))

@[fun_prop] theorem center_continuous (s : ℝ) (i : Fin n) : Continuous (center s i) :=
  continuous_const.smul (continuous_fst.smul
    (frame_apply_continuous.comp (continuous_snd.prodMk continuous_const)))

theorem center_norm (hs : FoldAngle s) (i : Fin n) (ξ : Spin) :
    ‖center s i ξ‖ = tan (s/2) * |ξ.1| := by
  have h : 0 ≤ tan (s/2) := by linarith only [tan_lower hs,hs.1]
  rw [center,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,
    Real.norm_eq_abs,LinearIsometryEquiv.norm_map,tangent_norm,mul_one]

theorem radial_gap (hr : 0 < r) (he : 2*r ≤ π/2) (hi : i₁ < i₂)
    (hs : s ∈ slot r i₁) (ht : t ∈ slot r i₂) (i j : Fin n) (ξ : Spin) :
    r/n/4 * |ξ.1| ≤ ‖center t j ξ - center s i ξ‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  have hf := folded hr he hs
  have hf' := folded hr he ht
  rw [center_norm hf',center_norm hf,← sub_mul]
  have hn := count i₁
  have h := separated hr hi hs ht
  have h' : s ≤ t := by linarith [show 0 < r/n by positivity]
  exact mul_le_mul_of_nonneg_right (by linarith only [tan_step hf hf' h',h]) (abs_nonneg _)

theorem angular_gap (hr : 0 < r) (he : 2*r ≤ π/2) (hs : s ∈ slot r i₁)
    (hi : i₂ ≠ i₃) (ξ : Spin) :
    r/n/4 * |ξ.1| ≤ ‖center s i₂ ξ - center s i₃ ξ‖ := by
  have hn := count i₁
  have ht : r/2 ≤ tan (s/2) := by linarith only [(inside hr hs).1,tan_lower (folded hr he hs)]
  have hp : 0 < tan (s/2) := by linarith
  rw [center,center,← smul_sub,← smul_sub,← map_sub,norm_smul,norm_smul,
    LinearIsometryEquiv.norm_map,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tangent_gap hi) (abs_nonneg ξ.1)) hp.le)
  have h := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ |ξ.1| * (1/(n:ℝ)))
  exact le_trans (by field_simp; nlinarith [abs_nonneg ξ.1]) h

def mesh (M r : ℝ) (n : ℕ) := r/n/(8*M)

theorem spacing (hr : 0 < r) (he : 2*r ≤ π/2) (hθ : ∀ i, θ i ∈ slot r i)
    (hM : 1 ≤ M) (h : 1/M ≤ |ξ₀'.1|) {i j : Fin n × Fin n} (hij : i ≠ j) :
    mesh M r n < ‖center (θ i.1) i.2 ξ₀' - center (θ j.1) j.2 ξ₀'‖ := by
  have hn := count i.1
  have ha : mesh M r n < r/n/4*|ξ₀'.1| := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r/n/4))
    unfold mesh
    field_simp
    linarith
  apply ha.trans_le
  rcases lt_trichotomy i.1 j.1 with ht|ht|ht
  · rw [norm_sub_rev]
    exact radial_gap hr he ht (hθ _) (hθ _) _ _ _
  · rw [ht]
    exact angular_gap hr he (hθ _) (fun h' => hij (Prod.ext ht h')) _
  exact radial_gap hr he ht (hθ _) (hθ _) _ _ _

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
