# Exact boundary-color alternative on a nonsquare axial board

`lower_upper_complement` is samplewise: absence of a true one-color connection between arbitrary nondegenerate integer intervals on the west and east walls is exactly the other color's connection between the two complementary unions of boundary intervals, with the entire actual field unchanged. Every endpoint, including corner contact, uses its real triangular neighbors. `rectangle_color_choice` is native for arbitrary translated, nonsquare rectangles; the coordinate clamp preserves or contracts each lattice edge. `Corner.shores` checks the acute and obtuse versions separately. `SameWest` far-face access and a finite positive-joint to arbitrary Boolean price lemma are also strict. These don't assert convergence of all joint critical queries or finish R404.
* `Dec26GridClamp.lean`: `5d43923f9b42b036ab3096152ffaad9846abbf1db0f515f9afaeaabd98d9df67`.
* `Dec26AnyRectangleHex.lean`: `982bb3cc266a0c36c1af8b0888f53fdbf3150fb5d203958cc4768a3d8549fc56`.
* `Dec26PhysicalBankDual.lean`: `a5eaa7c6aa8dcc2654749087ffed18c0282174263cf3a7a57048f5c8b406e84d`.
* `Dec26SameWestPaths.lean`: `7743ed7c70dfc7d2366625a712d956acaeb6987ff2cb685fd58d246472c79517`.
* `Dec26CornerPorts.lean`: `855d6bfa195ea55c30b0467ee703d6595432bfbd78fccf2a0826fcb92483d33c`.
* `Dec26PositivePanelLimit.lean`: `f6007f00e3612554ca4e2736eb9fb0379e4fe6f0269f5b7aae939c91718fd3ff`.
