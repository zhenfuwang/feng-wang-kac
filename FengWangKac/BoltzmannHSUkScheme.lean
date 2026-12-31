import FengWangKac.BoltzmannHSUkWindows

/-! # Joint passage to the angular limit and the closure of the initial class -/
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

variable {I N : ℝ}
theorem small_steps {e : ℕ → ℝ} (he : ∀ n, 0 < e n) :
    ∃ E : ℕ → ℝ, (∀ n, E n ∈ Ioc 0 (e n)) ∧ Tendsto E atTop (𝓝 0) := by
  have hp (n) := lt_min (he n) (stepSize_range zero_lt_one n).1
  exact ⟨_,fun n => ⟨hp n,min_le_left _ _⟩,squeeze_zero (fun n => (hp n).le)
    (fun _ => min_le_right _ _) (stepSize_limit 1)⟩

theorem family_scheme (hν : 0 < ν₀)
    (h : ∀ n, UniformWindows b γ (seq n) hν T B s c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Scheme b γ f T B c C a A L := by
  unfold UniformWindows at h
  choose ε₀ he δ₀ hd hh using h
  obtain ⟨E,hE,hE'⟩ := small_steps he
  obtain ⟨G,hG,hG'⟩ := small_steps hd
  choose flows stops hu hi hr hc using (fun n => hh n _ (hE n) _ (hG n))
  refine ⟨_,flows,stops,tilt_limit b (π/2) γ hν (fun n => (hE n).1) hE',hr,hu,hc,fun v => ?_⟩
  simp_rw [hi,approximation,mix]
  simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hG').mul (ht v)).add
    (hG'.mul_const (Appendix.tailDensity s v))

theorem Cluster.scheme (hf : Cluster f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) :
    ∃ c K s L', Scheme b γ f T B c K s (L+1) L' := by
  obtain ⟨seq,h,ht,c,_,hs⟩ := hf.slices
  obtain ⟨s,hss,c',_,K,_,hg⟩ := gaussian_family b hγ h hs hB hT zero_lt_one
  have hp := le_min_iff.mp (le_min_iff.mp hss.2).2
  obtain ⟨L',hw⟩ := common_windows hg hb hγ h hT.le ⟨hss.1,hp.1⟩
    (hp.2.trans (half_le_self (h 0).decay.le))
  exact ⟨c',K,s,L',family_scheme hb.exponent.1 hw ht⟩

theorem Cluster.stopped (hf : Cluster f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s L', u 0 = f ∧ LogSolution b γ u τ c K s (L+1) L' ∧
      (τ < T → Reaches (u τ) B) := by
  obtain ⟨c,K,s,L',hs⟩ := hf.scheme hb hγ hB hT
  obtain ⟨_,hh⟩ := hf.slice
  obtain ⟨τ,ht,u,hi,hu,he⟩ := hs.stopped hb.folded hγ hT hh.bounds.upper_const hB
  exact ⟨τ,ht,u,c,K,s,L',hi,hu,he⟩

end Late
end Continuation
end FengWangKac.Boltzmann
