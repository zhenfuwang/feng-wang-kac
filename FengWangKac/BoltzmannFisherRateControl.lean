import FengWangKac.BoltzmannLocalFisherMixedGlobal

/-! # Weak time bounds at fixed radii for the physical Fisher energy and local increments -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

/-- A large increment at displacement at most r inside a ball of radius H r. -/
def jumps (u : ℝ → Velocity → ℝ) (s T r H A : ℝ) :=
  {t ∈ Ioo s T | ∃ x z : Velocity, ‖z‖ ≤ r ∧
    A < ∫ v in closedBall x (H*r), squareGap (u t) z v}

/-- Each radius has its own distribution estimate, with a common finite constant. -/
def Control (u : ℝ → Velocity → ℝ) (s T κ ν q α X : ℝ) :=
  ∀ r > (0:ℝ), ∀ H ≥ (1:ℝ), ∀ A > (0:ℝ),
    A^q * volume.real (jumps u s T r H (A*r^κ)) ≤ X * H^((κ-α)*q+ν) * r^ν

def Fisher (u : ℝ → Velocity → ℝ) (s T q a X : ℝ) :=
  ∀ R > (0:ℝ), ∀ A > (0:ℝ), A^q * volume.real {t ∈ Ioo s T | ∃ x : Velocity,
    A*R^a < ∫ v in closedBall x (4*R), field (canonical (u t)) v} ≤ X

theorem Fisher.control (hl : S.Limit φ u) (hs : 0 ≤ s) (hp : 0 < q)
    (h : Fisher u s T q (κ-2+ν/q) X) : Control u s T κ ν q 2 X := by
  intro r hr H hH A hA
  have hH' := one_pos.trans_le hH
  let a := κ-2+ν/q
  let M := A*r^(κ-2)/(H*r)^a
  have hM : 0 < M := by unfold M; positivity
  have hb : M^q * volume.real (jumps u s T r H (A*r^κ)) ≤ X := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
      (measure_ne_top_of_subset (s := Ioo s T) ?_ measure_Ioo_lt_top.ne)) (by positivity))
      (h (H*r) (by positivity) M hM)
    · rintro t ⟨ht,x,z,hz,he⟩
      have ht' := hs.trans ht.1.le
      refine ⟨ht,x,?_⟩
      change M*(H*r)^a < _
      rw [show M*(H*r)^a = A*r^(κ-2) from div_mul_cancel₀ _ (by positivity)]
      have hg := hl.canonical_slice ht'
      apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
      rw [show r^2*(A*r^(κ-2)) = A*r^κ by rw [mul_left_comm,← Real.rpow_two,
        ← Real.rpow_add hr,show (2:ℝ)+(κ-2) = κ by ring]]
      refine he.trans_le ((physical_shift (hl.density _ ht') hg (mul_pos hH' hr)
        (hz.trans (le_mul_of_one_le_left hr.le hH)) x).le.trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        (integral_nonneg fun _ => sq_nonneg _)
    exact fun _ ht => ht.1
  have e : a*q = (κ-2)*q+ν := by unfold a; rw [add_mul,div_mul_cancel₀ _ hp.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ H^((κ-2)*q+ν))) (Real.rpow_nonneg hr.le _))
  have he : M^q*H^((κ-2)*q+ν)*r^ν = A^q := by
    unfold M
    rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow hA.le (by positivity),
      ← Real.rpow_mul hr.le,← Real.rpow_mul (by positivity : 0 ≤ H*r),e,
      Real.mul_rpow hH'.le hr.le, Real.rpow_add hr]
    field_simp
  linarith only [congrArg (fun z => z * volume.real (jumps u s T r H (A*r^κ))) he]

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
