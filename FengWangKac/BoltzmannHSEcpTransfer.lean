import FengWangKac.BoltzmannHSEcpPressure

/-! # Backward transfer of all localized cap bounds on a single time interval -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
theorem absorb {Y : ℝ → ℝ} {k : NNReal} (hst : s ≤ T)
    (hy : LipschitzOnWith k Y (Icc s T)) (hn : ∀ t ∈ Icc s T, 0 ≤ Y t)
    (hD : 0 ≤ D) (hc : D*(T-s) ≤ 1/2)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc s T), -deriv Y t ≤ D * Y t) :
    Y s ≤ 2 * Y T := by
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hy.continuousOn
  have hm : Icc z T ⊆ Icc s T := Icc_subset_Icc_left hz.1
  have he : Ioc z T ⊆ Ioc s T := Ioc_subset_Ioc_left hz.1
  have hi : Y z ≤ Y T + D*Y z*(T-z) := by
    apply backward_step hz.2 (hy.mono hm)
    filter_upwards [ae_mono (Measure.restrict_mono he le_rfl) hd,
      ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact ht.trans (mul_le_mul_of_nonneg_left (hz' (hm ⟨ht'.1.le,ht'.2⟩)) hD)
  refine (hz' (left_mem_Icc.mpr hst)).trans ?_
  have hj := (mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 T) hD).trans hc
  linarith only [hi,mul_le_mul_of_nonneg_right hj (hn z hz)]

theorem transfer (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (h₀ : Tilt n H) (hn : 1 ≤ n) (hp : 0 ≤ P) (ha : 0 < a)
    (hs : 0 ≤ s) (hst : s ≤ T) (har : a ≤ r)
    (hδ : fee γ ν₀ G H P * (T-s) ≤ a^ν₀/2)
    (hc : ∀ t ∈ Icc s T, Budget (u t) a κ P) (y : Velocity) :
    shadow n r y (u s) ≤ 2 * shadow n r y (u T) := by
  have hr := ha.trans_le har
  have he' : Ioc s T ⊆ Ioi (0:ℝ) := fun t ht => hs.trans_lt ht.1
  have hb' : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  have hF := fee_nonneg S.soft (zero_le_one.trans hg.size) (zero_le_one.trans h₀.size) hp ν₀
  have hD : 0 ≤ fee γ ν₀ G H P/r^ν₀ := by positivity
  refine absorb hst ((track_lip hl hr hn y).mono hb')
    (fun t ht => (CapMass.cap_nonneg (hl.density t (hb' ht)) _ _).trans
      (cap_bound (hl.density t (hb' ht)) hr hn y)) hD ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < r^ν₀)]
    exact hδ.trans (by linarith [Real.rpow_le_rpow ha.le har hb.exponent.1.le])
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono he' le_rfl) (track_ae hl hb hν hr hn y)] with t ht hh
  obtain ⟨x,hx,hx'⟩ := hh
  have ht' := hs.trans ht.1.le
  have hf := hl.density t ht'
  have ht'' := hc t ⟨ht.1.le,ht.2⟩
  have ho := ht''.outer hf hk ha (show a ≤ 4*r by linarith) x
  have hi := h₀.lower (CapMass.test_int hl hb hν ht' hr x) hf hg S.soft hν hr hx he ho
    (ht''.cap hf hk ha har x)
  rw [hx',track,hx.eq,focus,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < r^ν₀)]
  linarith only [mul_le_mul_of_nonneg_left hi (shade_pos hr n x y).le]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
