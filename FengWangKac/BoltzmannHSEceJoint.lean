import FengWangKac.BoltzmannHSEceEstimate

/-! # Joint Hölder control for the reconstructed time derivative -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
def temporalOrder (η ν₀ : ℝ) := (1-ν₀)*η/(3+η)

theorem temporalOrder_pos (hη : 0 < η) (hu : ν₀ < 1) :
    0 < temporalOrder η ν₀ :=
  div_pos (mul_pos (sub_pos.mpr hu) hη) (by positivity)

theorem interpolate (hη : 0 < η) (hu : ν₀ < 1) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hz : d = 0 → t = 0 → C = 0)
    (hh : ∀ r > (0:ℝ), d ≤ r → t^(1-ν₀) ≤ r^(3+η) → C ≤ M*r^η) :
    C ≤ M * max (d^η) (t^temporalOrder η ν₀) := by
  let s := t^(1-ν₀)
  have hs : 0 ≤ s := Real.rpow_nonneg ht _
  let r := max d (s^((3+η)⁻¹))
  have he : d ≤ r := le_max_left _ _
  have hp : s ≤ r^(3+η) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity))
    rw [Real.rpow_inv_rpow hs (by positivity)]
  rcases (hd.trans he).eq_or_lt with hr|hr
  · rw [← hr] at he hp
    rw [Real.zero_rpow (by positivity : 3+η ≠ 0)] at hp
    have h₀ := le_antisymm he hd
    have h₁ : t = 0 := by
      by_contra h
      have ht' := lt_of_le_of_ne ht (Ne.symm h)
      exact not_lt.mpr hp (Real.rpow_pos_of_pos ht' _)
    rw [hz h₀ h₁,h₀,h₁,Real.zero_rpow hη.ne',Real.zero_rpow (temporalOrder_pos hη hu).ne',
      max_self,mul_zero]
  refine (hh r hr he hp).trans_eq ?_
  unfold r
  rw [Real.rpow_max hd (by positivity) hη.le,← Real.rpow_mul hs]
  unfold s temporalOrder
  rw [← Real.rpow_mul ht,show (1-ν₀)*((3+η)⁻¹*η) = (1-ν₀)*η/(3+η) by ring]

theorem flux_holder (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (ht : 0 ≤ t) (hM : 0 ≤ M) (hη : 0 < η)
    (ho : ∀ a ∈ Ioo t τ, Flat (flux b γ (u a)) (X+2) M radius η)
    (ha : a ∈ Ioo t τ) (hc : c ∈ Ioo t τ) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) :
    |value (flux b γ (u a)) x - value (flux b γ (u c)) y| ≤
      moduleCost M η (fluxPrice b γ f) (Modulus.holderConstant b γ f D ν₀) *
      max (‖x-y‖^η) (|a-c|^temporalOrder η ν₀) := by
  have ha' := ht.trans ha.1.le
  have hc' := ht.trans hc.1.le
  have hm : 0 ≤ Modulus.holderConstant b γ f D ν₀ :=
    Modulus.holder_nonneg hb.upper_pos ⟨hb.exponent.1,hu⟩
  refine interpolate hη hu (norm_nonneg _) (abs_nonneg _) ?_ ?_
  · intro h₀ h₁
    rw [sub_eq_zero.mp (norm_eq_zero.mp h₀),sub_eq_zero.mp (abs_eq_zero.mp h₁),
      sub_self,abs_zero]
  intro r hr he hh
  have hz := (Modulus.flux_holder hl hb hu ha' hc').trans (mul_le_mul_of_nonneg_left hh hm)
  exact point_modulus (flux_signal hl ha') (flux_signal hl hc') (ho a ha) (ho c hc)
    (hl.flux_l1 ha') (hl.flux_l1 hc') hM hm hη hr hz hx hy he

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
