import FengWangKac.BoltzmannHSUjEntry

/-! # Uniform-in-time stability near any bounded relaxing reference solution -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

def Robust (b : Angular) (γ₁ : ℝ) (f : Velocity → ℝ) (C a L : ℝ)
    (q : ℝ → Velocity → ℝ) (hf : Datum f C a L) (hb : b.Folded) : Prop :=
  ∃ M > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁,
    ∀ ⦃Λ : ℝ⦄ (hγ : VerySoft γ), Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb hγ) ∧
        ∀ t ≥ 0, velocityL1 (u t) (q t) ≤ ε ∧ ∀ v, u t v ≤ M

theorem robust (hq : Regular b γ₁ q) (hi : q 0 = f) (hr : Bounded q)
    (he : Relaxes q (equilibriumDensity f)) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁) :
    Robust b γ₁ f C a L q hf hb.folded := by
  obtain ⟨γ₀,h₀,hγ⟩ := exists_between h₁.1
  have h₀' : VerySoft γ₀ := ⟨h₀,hγ.le.trans h₁.2⟩
  have hcap (y) : f y ≤ C := (hf.upper y).trans (bell_cap hf.amplitude.le hf.decay.le y)
  obtain ⟨U,hU,δ,hδ,hc⟩ := nearby hq hr hb h₀' f hcap
  obtain ⟨M,hM,η,hη,hm⟩ := Damping.entropy_entry hb h₀' (heat_pos hf.slice) (bulk f) f U
  refine ⟨max M U,hM.trans_le (le_max_left _ _),fun ε hε => ?_⟩
  have hε' := half_pos hε
  have hs : 0 < min η ((ε/2)^2/2) := lt_min hη (by positivity)
  obtain ⟨θ,hθ,ht⟩ := entropy_threshold hf hb hs
  let ρ := min (min ε δ) (θ/2)
  have hρ : 0 < ρ := lt_min (lt_min hε hδ) (half_pos hθ)
  obtain ⟨T,hT'⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (he.2.eventually (gt_mem_nhds (lt_min (half_pos hθ) hε'))))
  have hT := (hT' T le_rfl).1
  obtain ⟨_,_,_,_,_,hTq⟩ := hq T hT.le
  obtain ⟨r,hr,_,_,hN⟩ := Stability.neighborhood hb h₁ hTq hT hf.amplitude hρ
  filter_upwards [hN,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hγ)] with γ hn hγ'
  intro Λ hγ hg hd
  have h₀γ : γ₀ ≤ γ := le_of_lt hγ'
  have hinit : velocityL1 f (q 0) ≤ r := by simpa [hi,velocityL1] using hr.le
  obtain ⟨w,c',K,s,B,h₀w,hw,_,_,hw'⟩ := hn hf le_rfl hinit
  have hx := hc ⟨h₀γ,hγ.2⟩ hg hd hw h₀w (fun t ht =>
    (hw' _ ht).1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hg' := thermal_density (heat_pos hf.slice) (bulk f)
  have hv := right_mem_Icc.mpr hw.time
  have hr' : velocityL1 (w T) (equilibriumDensity f) ≤ θ := by
    refine (distance_add (hw.slice _ hv).density.integrable hg'.integrable
      (hq.density hT.le).integrable).trans ?_
    have h₁ : velocityL1 (w T) (q T) ≤ θ/2 := (hw' _ hv).1.trans (min_le_right _ _)
    exact (add_le_add h₁ (lt_min_iff.mp (hT' T le_rfl).2).1.le).trans_eq (add_halves θ)
  obtain ⟨hη',hε''⟩ := le_min_iff.mp (ht hγ hg hd hw h₀w hr')
  obtain ⟨u,hu,hu',heq,hmax⟩ := hm hf hγ h₀γ hg hd hw h₀w
    (fun v => (hx _ hv v).le) hη'
  refine ⟨u,hu,hu',fun t ht => ?_⟩
  rcases le_total t T with hl|hl
  · have ht' : t ∈ Icc 0 T := ⟨ht,hl⟩
    rw [heq ht']
    exact ⟨(hw' t ht').1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      fun v => (hx t ht' v).le.trans (le_max_right _ _)⟩
  refine ⟨?_,fun v => (hmax t hl v).le.trans (le_max_left _ _)⟩
  have hz := hu'.solution.regular
  have hI : velocityEntropy (u T) (equilibriumDensity (u 0)) ≤ (ε/2)^2/2 := by
    rw [heq hv,hu'.initial]
    exact hε''
  have hj := tail_distance hz hb.folded hγ hε' hT.le hI hl
  rw [hu'.initial] at hj
  exact (l1_triangle (hz.density ht).integrable (hq.density ht).integrable hg'.integrable).trans
    ((add_le_add hj (lt_min_iff.mp (hT' t hl).2).2.le).trans_eq (add_halves ε))

end Late
end Continuation
end FengWangKac.Boltzmann
