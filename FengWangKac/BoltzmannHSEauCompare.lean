import FengWangKac.BoltzmannHSEauCosts

/-! # Integrated estimate for both choices of spatial probe -/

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


namespace Setup
variable (H₀ : Setup u ν₀ X t)

theorem compare (hs : Separation K A L r) (hk : Kind r K ψ J) (hη : 0 < η)
    (ha : 0 ≤ s) (hb : s ≤ τ) (ht : τ ≤ t) (hz : H₀.B*r^2*(√r)^3 ≤ Z)
    (hZ : ∀ a ∈ Icc s τ, mass X u (8*K*r) a ≤ Z) :
    maximum X ψ u τ ≤
      (H₀.quotient / K^3 * J + exp (-(H₀.drag K * ((τ-s)/r^ν₀)))) * Z +
      (∫ a in Ioc s τ, H₀.total L A η r Z a) / r^ν₀ := by
  have hr := hs.positive
  have hK := hs.band
  have hB := H₀.size
  have hz' : 0 ≤ Z := le_trans (by positivity) hz
  have hp := hk.probe hr
  have hq : r ≤ 8*K*r := by nlinarith
  have hm (a) (haa : a ∈ Icc s τ) : mass X u r a ≤ Z :=
    (height_mono (H₀.path.density a (ha.trans haa.1)) hr hq H₀.high le_rfl).trans (hZ a haa)
  have hI : Ioc s τ ⊆ Ioc 0 t := Ioc_subset_Ioc ha ht
  have hJ : Ioc s τ ⊆ Ioi 0 := fun _ haa => ha.trans_lt haa.1
  have hU (a) (haa : a ∈ Icc s τ) : |maximum X ψ u a| ≤ 1 := by
    have hd := H₀.path.density a (ha.trans haa.1)
    rw [abs_of_nonneg (show 0 ≤ maximum X ψ u a from height_nn hd hp H₀.high)]
    exact height_unit hd hp H₀.high
  have hY := mul_nonneg (H₀.echo_pos hK).le (hk.nn hK)
  have hbase : maximum X ψ u s ≤ Z := (hk.below H₀.path hr H₀.high ha).trans
    (hm _ (left_mem_Icc.mpr hb))
  rw [add_mul,← H₀.echo_eq hK]
  refine le_trans ?_ (add_le_add_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hbase (exp_pos _).le) _) _)
  refine scaled_bound hb ((maximum_lip H₀.path hp H₀.high).mono
    (show Icc s τ ⊆ Ici 0 from fun _ haa => ha.trans haa.1))
      hU (H₀.drag_pos hK) (by positivity) (mul_nonneg hY hz')
      ((H₀.total_int hs.long hr A η Z).mono_set hI) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a haa
    exact H₀.total_nn hs hη hz' (hI haa).1.le
  have hj := Measure.restrict_mono hJ (le_refl (volume : Measure ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hj H₀.regular,
    ae_mono hj (maximum_ae H₀.path hp H₀.high)] with a haa hd he
  obtain ⟨x,hx,hx'⟩ := he
  have ht' := hI haa
  have hf := H₀.path.density a ht'.1.le
  have hcc := Ioc_subset_Icc_self haa
  have hc := cap_of_height hf hr H₀.high (hm _ hcc) hz
  rw [hx'.deriv,maximum,hx.height_eq]
  refine le_trans (hk.drift H₀.angles H₀.angular H₀.identity hd hc hs H₀.reserve
    (H₀.lower _ (Ioc_subset_Icc_self ht')) hx hη (H₀.path.difference_integrable ht'.1.le)) ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((at_height hf
    (probe_cone (hr.trans_le hq)) H₀.high x).trans (hZ _ hcc)) hY) _

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
