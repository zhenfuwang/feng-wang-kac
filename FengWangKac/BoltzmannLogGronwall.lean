import FengWangKac.SharpPowerLog
import FengWangKac.BoltzmannRootProduction

/-! # Gronwall inequality with an integrable time coefficient and a source -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem log_gronwall {y g k : ℝ → ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, 0 < y t) (hg : IntervalIntegrable g volume 0 T)
    (hk : IntervalIntegrable k volume 0 T)
    (he : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ r in (0:ℝ)..t, g r)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T), g s ≤ k s*y s) :
    y T ≤ y 0 * exp (∫ s in (0:ℝ)..T, k s) := by
  obtain ⟨hi,hh⟩ := Sharp.log_integral_chain hT hg hy he
  have hu := hy 0 (left_mem_Icc.mpr hT)
  have hv := hy T (right_mem_Icc.mpr hT)
  apply (Real.log_le_log_iff hv (mul_pos hu (exp_pos _))).mp
  rw [hh _ (right_mem_Icc.mpr hT),Real.log_mul hu.ne' (exp_pos _).ne',Real.log_exp,
    intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
  refine add_le_add le_rfl (setIntegral_mono_ae_restrict hi.1 hk.1 ?_)
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with s hs hh
  rw [inv_mul_le_iff₀ (hy s (Ioc_subset_Icc_self hh)),mul_comm]
  exact hs

theorem forced_gronwall {y g k q : ℝ → ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, 0 < y t) (hg : IntervalIntegrable g volume 0 T)
    (hk : IntervalIntegrable k volume 0 T) (hq : IntervalIntegrable q volume 0 T)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ k t) (hu : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (he : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ r in (0:ℝ)..t, g r)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T), g s ≤ k s*y s + q s) :
    y T ≤ (y 0 + ∫ s in (0:ℝ)..T, q s) * exp (∫ s in (0:ℝ)..T, k s) := by
  let z (t : ℝ) := y t + ∫ r in t..T, q r
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : y t ≤ z t := by
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 (fun r hr => ?_))
    exact hu r ⟨ht.1.trans hr.1,hr.2⟩
  rw [show y T = z T by simp [z]]
  refine log_gronwall (y := z) hT (fun t ht => (hy t ht).trans_le (hz t ht)) (hg.sub hq)
    hk ?_ ?_
  · intro t ht
    have ha := hg.mono_set (show uIcc 0 t ⊆ uIcc 0 T by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
    have hb := hq.mono_set (show uIcc 0 t ⊆ uIcc 0 T by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
    have hc := hq.mono_set (show uIcc t T ⊆ uIcc 0 T by
      rw [uIcc_of_le ht.2,uIcc_of_le hT]
      exact Icc_subset_Icc ht.1 le_rfl)
    unfold z
    rw [he t ht,intervalIntegral.integral_sub ha hb,
      ← intervalIntegral.integral_add_adjacent_intervals hb hc]
    ring
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with t ht hh
  have hv := Ioc_subset_Icc_self hh
  exact (sub_le_iff_le_add.mpr ht).trans (mul_le_mul_of_nonneg_left (hz t hv) (hp t hv))

end FengWangKac.Boltzmann
