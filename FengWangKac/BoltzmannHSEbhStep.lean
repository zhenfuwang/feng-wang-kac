import FengWangKac.BoltzmannHSEbhUniform

/-! # Propagation at a single radius from all coarser scales -/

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

theorem plain_bound (hst : s ≤ t) (hv : LipschitzOnWith k₀ V₀ (Icc s t))
    (hu : ∀ a ∈ Icc s t, |V₀ a| ≤ 1) (hd : 0 < d) (hδ : 0 < δ)
    (hY : 0 ≤ Y) (hM : 0 ≤ M)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), δ*deriv V₀ a + d*V₀ a ≤ d*Y)
    (hi : V₀ s ≤ M) : V₀ t ≤ Y+M := by
  have hz : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioc s t) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h := scaled_bound (R₁ := fun _ => 0) hst hv hu hd hδ (mul_nonneg hd.le hY)
    hz (ae_of_all _ fun _ => le_rfl) (by simpa only [zero_add] using he)
  rw [integral_zero,zero_div,add_zero,mul_div_cancel_left₀ _ hd.ne'] at h
  have h₁ : exp (-(d*((t-s)/δ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le
      (div_nonneg (sub_nonneg.mpr hst) hδ.le)))
  exact h.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans
    (mul_le_of_le_one_left hM h₁)) _)

theorem forward_step (H₀ : Setup u ν₀ (X+1) T) (hX : 1 ≤ X) (h : Powers ν₀ α δ)
    (hM : H₀.B ≤ M) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 T, ∀ a ∈ Icc s T,
      watch X δ r (u s) ≤ M*r^α/4 →
      (∀ t ∈ Icc s a, Coarse (u t) X δ α M r) →
      watch X δ r (u a) ≤ M*r^α := by
  obtain ⟨K,hK,hU⟩ := uniform_drift H₀ hX h hM
  filter_upwards [hU,self_mem_nhdsWithin] with r hu hr
  have hr' := mem_Ioi.mp hr
  have hp := smooth_probe hr'
  have hh := rim_high hr' hX δ
  have hm := H₀.size.trans hM
  intro s hs a ha hi hc
  have ht : Icc s a ⊆ Ici 0 := fun _ ht => hs.1.trans ht.1
  have hl := (maximum_lip H₀.path hp hh).mono ht
  have hb (t) (ht' : t ∈ Icc s a) :
      |maximum (rim X δ r) (smooth r) u t| ≤ 1 := by
    have hf := H₀.path.density t (ht ht')
    rw [maximum,abs_of_nonneg (height_nn hf hp hh)]
    exact height_unit hf hp hh
  rw [show M*r^α = 3*M*r^α/4 + M*r^α/4 by ring]
  refine plain_bound ha.1 hl hb (H₀.drag_pos hK) (by positivity : 0 < r^ν₀)
    (by positivity) (by positivity) ?_ hi
  have hJ : Ioc s a ⊆ Ioi 0 := fun _ h' => hs.1.trans_lt h'.1
  have hj := Measure.restrict_mono hJ (le_refl (volume : Measure ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hj H₀.regular,
    ae_mono hj (maximum_ae H₀.path hp hh)] with t ht' hf he
  obtain ⟨x,hx,hd⟩ := he
  rw [hd.deriv]
  exact hu t ⟨(mem_Ioi.mp (hJ ht')).le,ht'.2.trans ha.2⟩ hf (hc t (Ioc_subset_Icc_self ht')) x hx

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
